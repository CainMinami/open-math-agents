import OMAReductions.R_fermionic_k_body_purity_slater_maximal_R1_H2_R3_H4_R1_H1_R1

-- Step fermionic-k-body-purity-slater-maximal.R1.H2.R3.H4.R1.H1.R1.H2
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

namespace Cut36

def norm36by1 : NormCode :=
  ⟨1,
   7,
   (digitsZ 2 15),
   (digitsZ 5 264),
   1542201858966509992766122510618719686317526646474961159946749624023281059239500851547171277144,
   1,
   5440888158433847254478880217462843053328234008763662972292132673554135576996959004258420265764032,
   21590826025531139898725715148662075608445373050649456239254494736325934829353011921660397880016,
   (-28103872000838103195431515338221859830851506457228108187397697050543466063104),
   (-111523301590627393632664743405642300916077406576302016616657527978347087552),
   (digitsZ 305 728320562607199906549588079360767772863959858158215786399936898395408548277708685839388536313284865102974114141957563017060574407306021746091419745790310751094343661245449728870483091),
   (digitsZ 186 42457909080081929897110702704946157339295821957760967292218222851996312709606583975691829291143919915374157713788701443374916279647690495149109626956453903844054370605945959520468386800534466325677789963508460083825604898180143379836185731287059150370077313886029293354626776232549135594372222861400448728301185019383476860212431487567976206965259304997480943599677227518996529267491589617631337680863183695309804386242436343289857490871544456223212885864677849793515193975355374978758336484103792956994217532383236434521261401257987324740883771658671673759343590428887121381633473456203792191731168909481886049108622731221905502838409294671339832523475165701650042000597072626247579142740037954423657471145621362507751058841788599357160319393157389173100982629727850153368185534655438419428948461320258853280021449978731049404209081410310654286388305681667137472538588635181022754778680156611608656236271011200177231290898680829792112093717386689444800113121764853254171538984629025191820402561707206393818888237475257800270153485384771757079876696332474164501110587154108030759463684505826011987664023952087678846577999587090770954063737383448259330166351884058849990199029932986584448678996063342637704084592239257194222520376753013867721244649686763589259827471689091643240628888707575676748604931217925178646117885778450638377570711888482954876471051977787092485869846505840953646215967192284797532014305355015220606885535732827561977714548707267806495619165687329753735886956373763991143934413678812230398630920390659147673212841711183003841019983449944304753156012854131227484459444844455591545075640903319194258152879104250094524721356841686101180611118268803603331047767025721893795438764314070177947848117463925384806897985622241468321283274699430319515129828227597858899694881893469365862827351548412383342423576719103507736254058712304118778485532842748079326190840438469905044362165017948430897523999125379438168590712599665444364556341680442301018372492237197834114153682492492693571210404739520007759378605848330775137731261833970939642384341618564321272576)⟩

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 18000 in
theorem norm36by1_valid : testNorm 36 norm36by1 = true := by decide +kernel

def norm36by5 : NormCode :=
  ⟨5,
   362506833920,
   (digitsZ 54 17088893675733950609111325544562213814105581536851371700691256587585284469845488449210926208744272),
   (digitsZ 46 17360999059209046569636314864582093600357602291791756527081481386758057263018967040),
   6930928790351916386331122485332557066886615260893662427465674591981,
   5,
   2548704416656833834960507795111575501140904303471495819777153181576476984932341234198269311057920,
   52045811520297725846013191868124581964667971770694312012969163611075722081695328349716480,
   (-13164847467534154450337961303716758200130407163058613084337035263953065738240),
   (-4988680118840776632750812940220314716845225652025436342846621703208960),
   (digitsZ 283 7043619654773501919094463110510878269348701918474151944427646253385133019155457812306510799666041034376983579353311754743737708227264777515415213813706820203326374828095081614709435188771078852280337237483365637303397777109868906833979087461520914460925239749529182255084887334415056053154814352354234779481653216231600737554094128470901209738751185072709400182717999932850308152899485527234449474592290963683527383227855357310139107627195627023338734213164856165535541057572491297277826160235222766804073189648),
   (digitsZ 193 42977387814492012754681108884638631199418075761406126310823438066386238435862786662040604330753730809979495285165421121132317508352596734897002114400863862019286336719108706606801592568583144122391519266707833003079041120777090001504443509212704046958000041781956860284627961111309066156747480403626615875017462338027099194321914975940301248439916749423973973318798145965265984671784882471599131063743652801170825040389601918889256808825142990575916910351138659836964941675945041206148336371599219135142353914567552811036354336749367781898259434825194944095892975768574141112301893242610090901731080811848351139557104459130081770272518857254236380463908185911948494780777206535460153073828590158332711059224691537821557154499442872524478792809306604601021460190994928333315065457065266235851301930082689304498065122681257452944583376901992912132360135477147820220440190737751810690371405492470759744410108238838643634273999644600012957155728804892272617387997443446511592933723849993397856238595248739383917534166260765883080895453741208726140784265890646725669647026131276619671428413121073059433674930571518358484663549077354163258211683106562646036886940054392608384133921742090141303668573426662976179810271022244865864964513037047140232835646341832141976953979085670263978760624619754606502031463816308516750214210005499631256669157602114788059342943619688294254050944498477815244494650703627111686748441638379197325625641749515171912356823567413514404415610585251491311788467283111957440045270932726282806737352189145472274572216631710117895258723070310844153380710826694831639622127614785494972860542445908864518451028675856685595256695472190497429222813452967378339046965934167017934737727622542619153896159354088788643063800544666143951992852966620524363587025549317721456415408820093716957452186383899354202977780851753504051477101265732934326274661653780247170883868886743468040622103869400087062477171422284935091284193978370462705120826739375690753702340368952694256978988843978389605685357284465717390346068174847748246068872651226750824790658765069142429379365567098617316492100378802120555999908772777792531290363513697252967287095296)⟩

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 18000 in
theorem norm36by5_valid : testNorm 36 norm36by5 = true := by decide +kernel

def norm36by7 : NormCode :=
  ⟨7,
   63422940672000,
   (digitsZ 67 112473343532112394026187992298535320778421256902640710901229710206121712094606599552651813159873031644503182879453872364421528381554861639222994773799205497584720),
   (digitsZ 56 9250107035983379021175660348199729481999762044721747495961828727801975368826015857133436947952834995735301358324277046885106567315456),
   2261130859833404456422064175226526051866214064979191282498600,
   17,
   788142261385522756902646460344259168376178900713883951153676237730774908078072611523788800000000,
   152862684049637149068827736780357683079963686458534882410258261143980801209139200000000,
   (-4070998812591954606204408379883246664908576836366002126659459324313600000000),
   (-69668609594726654697633840093179810180083856256486012994191360000000),
   (digitsZ 272 5498195059000435558897319919390729027647066571983788632582248641475108359779036466961689223270263365676524032350882827310204969172711903057658822553859329540471032505470101525001198403908315747734680027192887051549047642819868738787861718126517555087404125103228340920874213033422916690264129824238403692385770096169553041596742865727399036016881506775206388660473787173968261497454097698543694297227359152066591612011103755814295380961162773355804485973590937304722777763250525513637015839861301696474896192758532425270926731656602978743398122780850133592151121774446597641281755686584283986469514060863850486506401993849449829803721382514723520460936064),
   (digitsZ 196 95272803646724151982838063817505489120754127159754918482608601495302545645365994810140914735053214221472583357964474712362002156917341496477198110066771177692573842107006283758791314327210081424662822662396990927535147574914565040379707384808584462216211298031921669659293517805032617968456020646313668059995663257935591703887131721314353312371079016940880793396330980270561589811461507591408037290491862078877357498426118840801173227091702975970633475982708057700303648914469256987117872825504312421221785664292074330502089600251967578202838228956615483409040160905637815823019318710495060888528613286765379965919470640762318906789906780274285884436506329804136439098879534310744316339739702091506238393866316865978313301105710784652751114386537389649019893407042493923196256716507328023872614711205185980628279616178670713033052864362395661466411226481090576459437358867906928725814345260734927838843035530991166962395814825686444787993788564122624310214755849890033518974304415307729701844027590694883983225401120315735705775112776081072218334065661822626087925837255057332640916870562301779713156020272558262621781173401494339146629022646380055259930705008429317457606695404570820383914475573484425303788760079939669211048284944207897788832766874845885165900847732246566791928330503591243528585656498118482515342920111497452154054962833592024277333218241350465036786573792572625428791008206726357062330224732961133793016744624802986520313584801599421379476247307041225965556980558672662429948800119950494752402815431628559875415652034542666905802603419561241043497317339545813183768429954363508659261489280515380301536082978896901220308917140972284960879640895957710048077343597068156150726371498291101804054200197284590326624974648280666440781129535189321316014064057204916679330524054924748400614314038614970673824485361602445805077685675820173762955448515635029347217383961406261959986611840459832432298777744158138281531656283445994799277534768905957435884836217795532538629724686933066455439904120342591630588430223598607449685395312340698168701469535691587240425922939235038897758149291786953620785759894895116359318336398290598103132210732062759983353012578136049892458496)⟩

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 18000 in
theorem norm36by7_valid : testNorm 36 norm36by7 = true := by decide +kernel

def extra36 : Vec3Z :=
  correction 36 norm36by1 + correction 36 norm36by5 + correction 36 norm36by7

theorem screen_extra : screen 36 extra36 = extra36 := by
  unfold extra36
  exact (screen_add _ _ (screen_add _ _ (screen_single 36 norm36by1 (by decide +kernel) (by decide +kernel))
    (screen_single 36 norm36by5 (by decide +kernel) (by decide +kernel)))
    (screen_single 36 norm36by7 (by decide +kernel) (by decide +kernel)))

def price : ℕ := 115792089237316195423570985008687907853269984665640564039457584007913129639936

def tax (y : ℕ) : ℕ :=
  if 36 ≤ y then (651860475549745954541790759158638046251403742781844610924534124449223870628484042411196260946959513274282388707159819086093584347876967792870959013666659909263691014107187416540178308581499672836331083252108787381841493183737623068991317031958561015748637355780614309182208813435693783319385402023744299927533826317522596615917321608645974533921344580764859598001844581182597452597402279871848426232759312224992109137389102297567742398659170611133538583899905717356362937617114791885670289603585105423763105009607703615435171345852071973205532682935176397499135269170461806575365910885529919531819660986879646813217252412312391068483607170971761845523077258829475466994624517611184128447879149588462526446475536863663511493532673350257939199155896489439401591900321697598979538713390531046590047394479358426258420691813377643440289647434716919110909314386775225262630384203328180028470779266179220130787469278036879011783490315504760487561502780827440197090786244815831801743638346485182511986267646173625426522690063781158753280371848073043269345816272815474909561624877903260093341418139562480446638632297747291828754559383779981096280278602171791695620148368362103283406010827001868680873158765074862235450422459854718866107165557015901946720659050474888828686950798040348835936059499426448995570729914720042918534724571162830468093226586383313365962112955187299133849685738062768514980618696414457152332081739875847837892011443498726250855242120706975340437173108361982246569528363714242801665183078054818235612017459872453640921929936438118607766549631404485641319067055504997583816486509947907655617231373960296025767313808559288827862796108688920998525999296435783435301600742337283004591578055181907279488063475159410687010886956676460031269175513230301623394291536110971248070628041168762551528783486859122182805827020431236075619608191012834567308352981645258400124510352282270402848002335858691604622265357687898712906709431816928744028390397002286844311943202151021074147176602306164525957972456652896894272518208858996017624367957719938591297339017569430113884677094907731303059180014103080379054863453101967726601329614666487127900350631765656538619274801115874311776628714278047303459922086912264336530395023472009112405304110943748370664579941984642048414535437177471967542414214488238462710328360864260151441990442313732698536287235312174103354336690654113131004815341830596441014331417323427571630193488518238640552311453657336986944796945565456301061394503676065987973879388525763650178158386026382073382861005089122717878720531936111251630918489393072552867044563973863668794996619109352210574558441562017716765692293098039646952359352847935273448465259468912365920481894181484148926465809069593914698292635332363444400084552757839722665615803812847075722402440741084030175170602513614055793644798414220648673248625879160689413613702713228192133343918695279931352445672890427514402357895940096010862494448806019330490373961031324294113262024295815233200429589759851403145077421310464819416966291337711125960663268868899629507710039543404541129263577591925068585790588718873377301498274481368823758065306119173803956443535336298917243971403316990471000310896124580219807746335133816353631450939915417092712835952895385748127798986303559394375887415033101908259001185529232520241852928710949504854527576774348140316040378350797673244366019173414878206002644556575434136578522863529356900425087015701676449800294996467252040122386223927673411007641322629714030449511624098507940801802857381202484139710872595729448694148101046272 >>> (328*(y-36))) % (1 <<< 328) else 0

def data (y : ℕ) : ℕ × ℕ :=
  if y<36 then
    if y<18 then
      if y<9 then
        if y<4 then
          if y<2 then
            if y<1 then
              (42074112, 3389971561263125167002493221875482341836891953612875300923615659874646900275478720747366700722578)
            else
              (12750179537490548097024, 120220187972866150194956965331112480815345037451012779230837482780520176638554493564990144559272812723454907675480394679696497096152592163626518166234410818516983985619989380172582289701565032872539864309631384665631098960599792584027281253760986835370812955456187052790925914855895332367484121725670182323075250766528409368463523457386481892765795078858574471627389439203700697670308629016624859163941604567532169745452717071650409326630033440210361259171310754183943931113151611334227565240756316882488912889862135508427099877691460647646595314116812486905321625740366214915699088009379744177220289065164779881601031792145547836075079232014847760402507839498302531868559665683979001116377833828693936456642270240179001557467172949888861890614826439891208183327375760354705276270215751593563056729654289063408086758739775100646325933031700690137285573755412632185796892354942338681048721274432389909075610502293426273540253386203286961787545432276110328161568229562644647321655845929255824298407920607943134039259599064428225679573917829826105929338663857413795335267312181140053615424800397419630080052358886613308421399487682714526003522022416767846539612043965778979520298716000002957805097807697732912506543996365045596156974147163379243948086135989158592067385505978211764420507602871561127399276218373520795936709132876208083288302449207867634634824385377185220029299815285245238784773563474031168936355234633662873171132416)
          else
            if y<3 then
              (101645623473335535457079296667549696, 102398194800058511483491157244627963206845004816739192259553753677787191609907491109882797948139375812087158401640030167412918863577619464880039701362232354483569058734195914658287418772387371162192407533595914513108414285503081208958454989244388046907344264886851302813366343303937147542435312394572960550792046030182177518963971174941352937899690084693694761868729893363370828131623250766962436523464544631415317387387412961609447343570453066748776667961947237223435702899974078787220627270377280408795230427200289104929363180564838335121025748976585174940461719229251364159072196284354568956137529811350487977415246094613147294667706929238607418950681344883709538755643036173088018611553390559893070763265144749967030028756774076297988114577728116786776647913232747104453003469723963609674609898085785702890381206533800151234355297663741408333078778129271113227126458975030662283779393407790858925448004792053566303291333031182170537281866985136865940279518778543808108414613980146785939782560308777620275015181223532038991408896759923003341345360370666243423219711012684966975045571716061780923993862387007893097130686803151974120107405018499884110664476072744141091693515001904919346071121019252698763149238507111501492237275322256035732648249981106865833696483457493140095267768735482904727104590707515250790721720482488752679967262411902804224876782800210686130389626428679038496368126016911408395770803319180261556050818180287155232642350118659026681373677790085160022709406873209220820155843798893727097833220396443172238842338135854322747263029023806351151054346761939440670391455049684525048525396764436834753324442567390327844850876794972941864264905806386317343473532997123214468614295019506477217762571314712023004897552990884770750493312590090671453185165289669828665733901512538874202189512917526759427683667162609642069855461218711735544112740367953471602551621146392838613469618448631964036364900694421534357253647237120)
            else
              (938865810820865019773076075506653884023849353216, 217225187831730842460484746310951290347529912099919519924573219683167266335911391379715279336813490134233545127906885289086379188701314105524731997190498672789658787065140727948176356696181528713946420578527110727016033342041057722544662132276538196957058774867039989011766573154765450615366932350781982764455131066761363401657773398648577705123104919657987953993904103540665706441920885743478036226461676694289728533417470754071728246431571350077775489650219431780963548928519723904681502346651726855827990612070593251295481935592855448952557372254663040288782540024875819075193234969697408644537591680400735751656262602017159829765113528376167114495036525279328233611489823252619215758549776041287986093882173072624911458451799330151248392372850436866496817741980129457971382798968104414741243276843727002316009100709931168038238127589069863155979559738222921342100421405588615392130295613603826826382858448445360372394868460406165845126895650602469788070817703593980766666527096722982955341151939826375196267665031682145726135258956379063841683093949383806076725374309110376704411974995484963488151769874019977611858030253835353841907137135412092184417416190460655872667459169293697739659024645159436842935263418633390348811611582600295261110701803924600999044689911938579030853039923979847941717931078624330985452255944544471834472460514576277204386469205975694199148920764651533213307991432488678654047333406174898774724138629007333962166985181074462823226440680252206693097902001082149789457296788134327558610752877560476465048740797839293004613902836733505713131810105154235197591878843479876994165752047227410093468691366810524678411116008092774066385252510385152974569119432995463967098575721174016549785212692554563489480257564245829884167912218790250475099889417257146001159624747093546184080902051972552332333887504293772107746573528881599313087926374344314581217332426519846705524986704083459014710093979893388684069054538302294221358883665639222838743249039802473939951106196160621166647695504386880435661373700347576767702066479472913576773753769049640625243646703899485821589877287454875763516290537258299287860428996612050461585467648865384357059254383692632476919728092804693808956629535100914631308777555102395029280958237100035123502055778138858712231605524308960947025542343430949157024168863046855129288573286145689028779350153417598578384892034401359596015388895583650581484060448631327175180907542554062263655005016285663075205456554044105688950150695192234698307580825503040838416312092183956691785996990409518278680734058166114781090512344490286960556391328373093961910655014719163747179183665577984)
        else
          if y<6 then
            if y<5 then
              (8254439665675337682267835593439511332254221733399854910537728, 4482556116675023454715897654368395156362680455562053491355264983203029037371875533071067352632270647942975982094495164691361639742483850377379323223890570369300697123198729841698791687328078402803575827813485497347287226128261787729781202524415874707703216785787797672352174331237208120893804758833244788173897413925917836121014677848288844260225847835058914076822122694174942463615056333354281135481460139948022883682433357949890417982498876865086999491233484856092970394651113637696844071849362312551255750137280270381596985953103000177189150248396994381624872519661225495238341809462390412392496487116049408422394705188770157724688721337177843725381640095354033987926665959590834181271131332647998338474907608156462417525965597541834359647249742513852844334048228117035809584624463392378808456778844511700387075052084902723093573142725065079850683362191174487109395006320241927650536209701582216527453954164233470298592927829041132518705988306560588928360410057896163822792997528987734724931198451035742057730953398550432597869481573636394683552372885305610373611995244080620719222318109845351775457402165530250979760648142525524493362594706927827353329098696659593494974015681905055088151291625583780762284084434676191644149320549979764352779258419982201004760389945747289405390420562033155283080172903503798468561101408943522897034995175781602918936099304548662322936159752286074330091880262761388029095831258956052044049414962059140932835064383918730682383246832584427376619022909711148580450853254226933944231362692357197500535924963923294399272852406913771163582618736842174404142654546418809500868544788837591740009185269834744033995460439672034999553706549075682485106237134499255914222367375522559976931203222385258569639947171612716889512571676909121322933943242802618005871103316659757208434869417581922421401059868348282225688215190987173568105826868285684386545525709323359070584162415289692876266490219671442565565325157201654255953577885086105094755038677408186087196390310972183426706847456316611333574800179079887580464478561077238495141881433990846692776863277307003875586712235976105596790583634070442280434140655324415471691051453493224816130972587124931215042638767095859069021484753660868314392282304120160872255110386450808396841242134326181356388468643480722673991395984151800271778012783084323265006818111654791313215429993292902740476687670511606958339097395753404032686825786268161674841195666345428727717716292290824799772476141302020562830718332275862563404225161442016282633082221077216218891409604518141418863305153139456342590614469566482075617489614507176159448448764199846040284621370051238360824822403771386227052430755940093160289264178803294747660907445589668026180300772091409182030750354498312852325480023069979428381836490070281471286150981379725140289635495573964927256034371369552920806812661934262494854358770412247602363868064023846213966566746383321591695152173135424477030722274687805051055258629210117104876200659892066242883752453963943921550174101792592816711364957698715238376465218950933820011696264548376670908135673865378434879560562882067631515086932574384118638753844684907346913538457876634898722095899227876969496380560736804349697163576475648)
            else
              (72530992241892315089396889981136786938790615392004890018554734681862701056, 812314516475438449036983908631654219729118656616289381191618971259644674445489382212810163110095313852628373256879953778390784600097160913019589332996804444210416774358847013278668961231500033249950430081972483954573234949690279662900373955822205962640281355789517653523662368776466226011968823317606957436137716953607275118373726901509590366727888795107571410748939716222334129749283053614209762600085757838871795812724092671454182880020887753358258764097755404803788394551853407756624770257576059653137058002683654829007508774212937845408130489740123175030316926394816876267766728678948207053204118184426927869492628253919373430645304445434563835438699103103195836297940893587588198698355903653166262651620530517846721957796783045860513557940783533861043838786129091180868492147934768076293683955331942663191922714950707496155697239634059855613489184577277750271255815819550353474291657492135062544361131844378296674519622157668583256257237215057401201016514495911755963941442001307832440564380592260387337903055840348844155619169011434524743398091271501764781429296177619277169785290147821768552437819200785924680372680160610394989645477274443071423817185654156214790192449893798705118581032025446367392965417391800367736959951513908330451010165983066446791689654480294332133463612070717009758943329176633983312434918454139870027455853956840067404592782650954426097701305888642561732736903139183781657380395757793442628991225348320174979417844046907811182681153576682831100459095630542891353564751815411646063454070076077167075551072276930952923007884164903184940894875278074479454709735631215293715113712507192343169381788546470911835378792591399394616799989431261145371091772101608200291822077590988086776396078691718387718145439752657043289656217295075535656753340687784315877381333733193913768913650278885674849372197771439024557344905512616155204424937044889759126370230985119245055221943670178535966040406473942451858302386621663004830033707842676074813060794185912438391259381494493720780436931557049706183474679674846599058261901599720763774914085033221946840543407065335128829186379557201919173157172021400158732706575242630757348657954548112099254420585655950220356221612481853581769484348280192891252592395966191526134708091995332611974635402010481016198333797127178897618848285029692331935375660161772949378327752011611996249945540601422732386023541375742462499875609932122192569193494132584895345239783347940901383006520404371935061926725442142449387437360432775392524334629623398425010381903929595547454328826888901367989631601619315121327628818028638745970410322449237365532401702668229238331388260187813643648785700376848812144338835769350262071720355458144146932671029028225889798270921082219340176084855593045032264719492583032031671912549269897463989205511036378368360570415871420601807030813107769066541765385221556390435787064896776463401950019861501003387008448505698417158094490340460068750446033784141634496180058540917940964055019984682300769326084241479114695711038955875447232134979722038816041182481819129606489657006622168774403625479513076152674337007055020446769695743054510106668363878311602340816270905039872835447853408260715557433685972990206208446218146857930711145473609649594111535913666234661934917182580044026031538647071390194423680953363585264411489414339656382044684584453478022446349454829864863602101407829706091686985865548069749869523689766474859486035771424289690542370956510798873062050788448003002928695098881975420023359946707756293629002595695629524032182192951396823804446387174792129809453793932468275409815182378689541351565149124520536334455943423645740350357167607655375118645284523118698589001684829020471452825346554648113986815473377005260505088)
          else
            if y<7 then
              (606543056979880737120589651032345792419008758743772968415159941371180708413496300666880, 87414401646245218652700345121637993267945994921936958564105617573628476981129908434339061880785287306407914648609118992587511198911435342545296659862319699118417051583269251673813566710910497292074344630981183076255556036422600256785583968489934522147350321005952461279987176008530904404147249545300213267131663024818318355659589727498030218279614765320129186873774505937948595892249263109702546274558951738484033437493609348242081547750403504680179890067302728795226532218665328361036705238625789013213865267747615522546970656836393044537797656059136231523102897853353734825645601980025108458224331746780788237621694505656845379039684585145802694068810536634535878632786593239223787327428752268630957965072956942260012795788324534821588184749330282955661711840195887744424337572041147774038517428604823339453586993025502984825848899331758515615770010643666397421002052450035858971830660954202981875121862560940005494395434549084638933341984968863062262290640725509280704311856774998458565742947346791376909925626779007233340228742000626525661658446118410809842595212423906935343899853314052439784068775953011592603110808471052387784847483473510689912166670781119160647772383505059608453420669703521549898770440639907684996467298286065863597120641777628771253021189161372286012473262767408221256396844219052799847282487510433046702204687192886482383309539903968460265953318720044767602488930592384231374742313869790327650547556134757512587589272187605081246990229826385599660204879753172018680315659611895253929346160295364891998179957909769799774360344077327439295349443122417242978636994327957547233564484303540334948261244880592505871517837973030526516242991578405477709993418479522167096212475182786808194278249285166907198821492813534559379667608911668430659188163336199663754906683946701830467141337596536762116828233109185945676253698024935450219839472308872738147905339612256353525959172906513273595260468942178219520837586765998424624558191735196391721405282919580438666140041635816739615088616423399111648490679060256351997136676534113683513540281083269296060831395522686571763426487470792391548437155347317152410635462416516996613861528328033362518722813277141028243800544759687800115880582360607673356888313268449434531168630706103827114498812275006835437172657550865273845686854519949446052173759641234834213597636857025988153842390295342868457644177116227524057123968361881019030210145358789935481831555408135770454593248885167329791560958775967853838354393213462137459580716821154521266026319992920620858811748529150646333784884486826742402767082587767276714993989802752236055199566461658878362456971199609746681318486396625384550657055860282902659886728746579419474040769023394365481885264526913084509941018058344771086781015110550869435467953584808417849328691368570803639485675114047265781559017029677265881995526501596032155149592209880998942506565468853575871499238735196654383562685444955075844648548358093787299376887815401578414470520747295444685984608777254327579760690590793139627564178636206893310378820086311157913444302526019912622086582840837356955604376411313919535325791003287436003596652820432624829337546448242764320784518252200431071117246286597689706065153689296101189574612426277265306440516944691515489381502947653845301711490095374277835777806289989479350631123996338812912933054937089444800163515569833254793064377070083674210420973153330013422308667913417817671866738582924465134632242745599155822592856279719488602155138511898318605426082874326080512552208180428955757080853651316201205624916361046505651573627535581665035966514030394882004012032372140996074446758825545339747703669994211306679350008041436409866097576326938927124122136732790309492660176633089683406046474732849980291597507303714508935030831099853085464665165187249976464434527092440441312809635400056113800969392384170916615098653752092610262482722559853924530456199186267574478934258118787243821334608797883696253803687660753101130756832617312055731078794249660125932438471750388637348675549138452346959928227090294799079731427220417345506114944247976397933128044445944406372393064333312)
            else
              if y<8 then
                (5329875148020974370653321845226118941177914602565484532897228777705687432355030934664561672582987776, 114467916509313253937623762542499913212098292458398518987310309668676472353866660150643651841989427288376098037276910595356897377691262114604779458066787437120203788923917781792552254981820304854977236626702505048959497130293482778537584165074859613620308747879592981751100852787561888146482150392162387710289199609324617077313192933866879748398016265722518990699514491654767570675482781986109216151131223567796080113056607725730654110297546110719307885194846571370457067322169544702942511059516347333088357832272460266982957194350540140125534412610065798274318391910621932953602554196456160485099913174750546091877454659817162856587502119591867160890650770911340823727164015823387498693186864385549977361036890222456099385777143673208616211139304656934607255281453286548412487246980293786760730257397147600636262702259070472219669164187557228192665960816876655268014453225479006164306203668753708131720147268767563309186610581565131258918644638306929080262628058257769146544669676229216520645352050515941500023917304885361889433362216510660789399336248074534704842881050381457132764217737657686294991084618375402049078851458780972388974818540308903472512977375196441725318623815754662132588410697526251232886034689879495906522831733463869670669352620799498054566801121306547018606659806379693891489116294074488542601160939348651528818034084803909336705451081108947958757865337475582798309553366847690134398516900727718596309815303568964010306080578666229048229331654558640719166842403448301639816952239465826557536426853267315327696734290230416605785747550093836976712827618503608168870230404481959643135924726276726053355848275862260031054199890680363576860095132860609293308606964564859868238969335224731814911417463390296125531800377693261459127063847780233121136118023699560252282259478295333683396743362075069010950410460620631610431661084837300210199302137924893824895048892555559510329351691755688577941519540560628514219962665502979202502457584458437208278261265879849124090787885300072902404283330321863960462124869245094909326256546761916553366578529015911120511784773264336503539889954161337164931464244078754424013455799254658082209834455580977366600370603791276431697313742529679465265053102556895621380502887324862927667735900776464909892017313897478111120463642776385407506167937280009023568276597343844394739720937259631694859216780572960845241362958371775813316913731647131723768728546467755245011045933626722774441107657748951462215473892841037328361184277348614985184805327696060209036216522767360326409606466080457212798291270970198374302954038058690634318602350267284431999938826230769714987209317456293346679784538788378755534683951356521560937993100514316579542630912877412267754634741582058989295254299069292257125155730428484217008243876455717224413841933995971866771807135412108520451079405182614076218404979572115887622079646309476432536180780459522832991931318850014836981872483552860106876766600008985014515454562047174396311724823879223133888722079865059512545852321529248289870342572464886035457770116904604430682757577292744977081660459848905116318518148599132114781372684967395292277278457448290486305797201391963651776515587138937226352109944255454334406256984482502499916229603860297396143637230445739793133532718758783450986670690207333852552694779986837718370307745173704922556828954245461230212712964275718259195600144257574326185256401839779996464368553259995615200726099664329453067374982175472838967994276411293468706692060698449249556094597325012275389651646574148216840164754042624161863701262402039690139333672378544202283283268883340956656252131872720833859426140793193507196220852751265614419617673391700524535826735012341788061188993385015015340396869749201165847241612087249608932826194102409983262969790354769500111369437838782287790553378802986630561154316793625766469576445421453756461210422092558334217050415511163628364181856617680447422816206543929886680002985328753814386749781823150991497669575602749288327629465988563998938888202272933513978970589776536385340305731606418722629425960115496691454543709786477346979179278003884830049857600935673986249933609738425692594779477489881100101105110530683910556128742567981076322303535703340735818435755767594708177959184623318999733200320601341020947044492343776114164319487071552005750136672903533462735197275438692606206518500782500784840190247998404148145700836323013806542746627689163675424022524460667069951007203174999340010477742047486895307242569447795978700952722459136520594432827316715118791901774448951296)
              else
                (44472515947755583917964369952214115980559494983961859342086463392217106484789218962704196303439471338867771834368, 2130473708366884079746527347215902299148630657090363599001059601492218179450900755423611858756196428739145258017833167644979140419903602790890803555688287835820003563361374511084840240805705493204555831944051979349888295711559071590273229532391979789621416671493934683712252738272326222254530481254886943155543421005069080330797486473536637062051697696468700307397337665748362281357107892034245331765010498760909164621914353572687496853374182236487573960800980086358655183048294823317511478604795136961007772756617987592377404605109792508901485691685188797319554934451504030131596955156004098985187914578162314126831590570758896514771546010129433233716311976273912773871158889627437739451346421155975449913110312134798652261640541159676374791247510907107309407045005848484140253099654367791078366565131352855439257017659422953192475084780310884388652901527169157386512435454900278494637563254717077179160923939184076215399646776793969475133802729729389599317043689938000130625653700668472009103699264758560422143148375931322112777971133123536137765331137091730608355249556656014102979834280168936676561284969961698645704457602432706297044421355536175063288936396380723426187387655141209776731680130563553626673734482096456599336865977774661600538234800343777474024307752923125227441970010357399084140198771219587296213878834340510449508580216235571098499332266660308611874830153913210152785317647638188625414802075454128782181325636148527953917402162845389299397237951450615193762140068115324366869740404160987744580870875055476684114653014350068478865537416791876909897596524258758228692248894599581534368892823845589511064417751781957665725250511465938636715908126060942154060280811626160933669437431889742310833395323350394068575238895554581554564738805693549476406843858172538435734273587736147072147270713531112154256118518388924975407633301880160951759475104058761739896916177006020355258497641470707441726749735479043240280741681326410565706179666341845262851027265426680104465726985210118977827879610152814159284743230198945087361201020660336728153405274613020333980650644586872586855409658331556653140102306563594019050298914804130302957517890848580459477805888136676885244559823720718237016209352214925832066635522944152255487828249898547738999702174708784462681692554565579294737367166109728484802829148336573576784019390936264868889174958700636244385701307347017148689329676349988774910373727646815894728619518464553918152645021773899998289680129047791959213495877539460651783182167513749443299019182692149362523477451506064344713806627149661293339805038722859386019019094874066745159354048698963489380852515233054058399076206339158949769322430399917395588142010188752898037449824613067021673256395990606511437672201978956880863525327859055310861317328678431798519294270182447003170145227881198786072958259500230240088688724510033508762557337294834270070096575415437525195208702963422077629650399271130360774658368933231845712307052374925910986104880914715017541466976714393450733549579119473221720623344014254191745161050446303571706797565047026875990916464056149066786125632329514135836751058899283070936811996299743616703485981531348037096828191262035273725479840934458605375596491700679181598587781147446761646592899964268434561725958491360381777164648168009985829264000193036291207119598833371571897340330378230044625806629119803828232452479324515238558170613906564025776437226326370403770982634274544011068262571992340670815589502638161084702804620682355294357488417738929972294201468167517148841772740740698675514749327735423271124968780657310948894448447995140906995400188840179129729834150698770319100706291772634186686192760642432935161830106737747694066176855979487901821798125821022812704977953750653183237097100600760680344946991549015020361966003917549543213843227993070419980272737070006813293476991869808409666795986655087886548929545814716210447251664798504298316824131108350909013796100422009701260236755110795265782997793714994989160259341911571499299034116386083132693859647509141827516147732131808705659577698475824096731005956976710716018946388154345470572856406798671404245536602530287973210625604502632133209179777462473228529152084003269296023219754296851941369815626220479952473086444147960798436882609662309660172762007116568459620379166897333406382188325910144277059871736401048917140048709671271848772255135382675331521912817787254574904147347084865132872386018294933063721346802058889341620046376571261458607321706474807347685075586133600287095195158584222018851350345572721576308844475729653889450980766752044983787779818709113141165012095717058814572604271375240313872397106693929684449893481353586838612452133875576673655615238681350277247058029853429249506197498221372524790280264190357510804642637481039522397544467671213526212164689797895567048668849191772612798915995569813922917441411831723720704)
      else
        if y<13 then
          if y<11 then
            if y<10 then
              (411925468042186046792991458662576158645696428327481756237210838994821931548479412672720923391025504112557862699158380867747840, 333613894755819772931364878525213120264430261084324569654952667666542189516690784812209263099672393856743598929185804118968635851493937568778013451141049869015068627606123662221647793259342555427862918263697333271444896277269524575620996803961945711755918602241959614318941828958706251915206568105315029812204800087031190577185605786421238669982006192524097074748289780570735736383744239700347897203335890521416950062062180113103007774922723896934299162849316270480463599854517295469402243136659478423074722835715846393570422682283125292393783858103020819790267117568693348626958248985777295428391548094654845134489802850957469997697227175013119852519548105625727337209465384957512915784378194248928685261778945911498374237986674961334507959053403773560628429622779341868789297231183177544324916182250584547461433183539317807894302500170687021134445176201619620051003786550880478126916290984182447722937800740240300072714511541093251160615722598575603319327276042208110848655361669828735067311051896152303698850124038192013725054988637409895727132466539894284505679810553400433345708323308166761455694623500564717898767153915573022011843278358036471044655768902470072021354267940436436511887278644738382647414578655918292422368119245417452046762963089094511006508068338503016511321474338585911785221121710890352548945647009061247253398689605302116793849112424254261828615164715319860906869454495455179536458638373125334679464124410393847396458453254630800318349203054808038758904343890873843278058765688058182367179698876046423916433635131929062199738075141658950636779118511545440758595875809326684922046598633635231444803444414591006198527294848232079909717213432571748866730873141904148557446211152436510305156453864186375288358684268772053282754869606068241580048094234821934873899799569232447512345708064153787639163868417072506922839614103930547842240630868388885684744867864373269484647143403944162041107244168185019555245991746807622552657181525558756442192068168677655500540389244304746372614729334027237924497005333009088136838291781998667311178655094802992001143515050502108214282036681446571520219841691413393794414616286807060108969882895526627583243725966356979052155409576736550864134026874939069415994191660691084836171244686474807337036157016854447980669993240493744358032836162907542002386556560694854629553669098755715605716668951075125741494287147033739199044162553518461939514297983609519396278812642042206856527333178686325649661294194414823476917302568804048754302538891855578811864198132830463561010970050905218851023992211310281920966490373552308154914337694329312084313046435752092518425039131295649213311624065924506063116738492686517186001575785493479253140724420971609620343240502430836405026820588479435406909028674072295744871534357524585506697217900807154746160799964405429329477144271980986495791595715928798427531873769800351123981983353378103308867421655783883466235747220985306704980207164987477271893932839734619938290954364170106170671773190982640071700423887178144858905917943894448864288163119010586973974660655176824324746641460176234151936426438323337902736035391168930554891732293955064928659947402565299370105481127339024176737744970106286358124387304343887939289572031003909148324532609439494350027345541894437379718647598899711648901880285551205036283648677757646939853914276419618810972260886337515628310621601809061707083202037827746796978741382177201348354005181688751912987619200494081791565118407154286749198379849172452776735918808074543434348990713701211382254716857262550328442786920455518347309459397261065078379718457042826028270283812090311724851219640995566961580248649957424456192165340641258981052882069447051870616864282823723277721129207390703675284539702467309195367129480410271713860501234393383054129521210330861574959442339720338809295013238274621967478540290015982124382610420080894977280722152359524792900022464424082438890959895671975322725228480056530469475944064226005984104967298791499183999804659121078453498019880761542257228042597356064506014725591583535715280501959659464215993382996653593619025479510198966307324565225225433234540190192360976302958062127670955506839403080817019683741236237942623018199730866370168009587265009484332960880966039182035039233547465476354129294302119975423245140740575170324033678865157384714748621172743317764266454265091041550807410129186594200396147397291562995869209416926348411684269434410047138481797220576710537959133981706925755218492680003114322187127052650444621736237554721937651002955855305214121766037903787786870431674260968703576372842680997076417871286476728627111721734806853024741522869106563786033162647589120059356639109267269637464189633704598540512500454496686409156429582018233461447220019638901387474059406634185499735090739309036808750878784360101744008574465999645980459388906663761936035536141440836074799452564829912200946152483646390980816022775897320507583451113749940912022340318220535952341905596909625605293136169355281249665407566078419959714465610816231101200317477425800279844631638621297130541301740676508980915791304015610143694228355998843396627512708767304262910239017083694659896875105315262859441574100094386392550569546838390055915152650523797051817211945057768562807481166108544624854899878115766191105732250992000368640)
            else
              (3250833127392341469894268262343615863713042877441418598549717162086327083032520158808883173912321801491876896671497960438917777041877237760, 10233132328892031979194682562012317316417467532668125385858040335563517553017856390170283173096653919566262153136068910138421381971274944084503543050056408840013608189539352161426192016871165225284287556599338180267563093293363123311989981843923486578684218597368865950804834376534117176914338568350117490983680105022149130531127353778592712456708245903337465187700959227291493270423556658287727487650288831867341247037928802327693239597977038156265225198808998472987254456825973143171143691558428789782813551162748986607285323209240999582442942781840205992294371508070343716415302441815048600293517178257802360783217941672708881003681590208715816721327235191807576815281657259348897220684555677065614813271308165835030243864801033388251360584682281467394129577680883900202954358307205453019360960831026087104957243797705304167251115610822612522566854907311602924280825389950730567833482052868691866870265647100127750598351529798584111485485043460904878496565003351898367451969505798811975649207624919629860757541235068441642080532593039587378533769113945674892220910813736379909452343372161435426830037462581536002125512638999374918623306708166492907505008823833909971321211428585692247101884448332487867024230655240735632574191558031531818961682301728802983080778025440138731955545887661293352298106789750968628700944653371527948755896622377606600345973678136888630857219122759095509782289081384615260223998852151545361676500739162137577985791543510835738462989903480054583716116830910362767115911098671303822971620436612345229402727918763847123814623867347087824684391549280108075281865339575193739485846892491879434172670650876444906668302212421892385310965275726262188841815033506600341770749958355738094216485532606709966326987113675656399056324436941461219694042129051671211277522820942818737830004772530111576295177457380281846374586060368115920581537536629006149935353575878011571421077370483089266393851585920486809048416980420661352880119759074326596396071174081429912142723254213643311325661071348710825030211951899538791123103434482812084562231488936957540125717628331886197987581280309110485742362764120677816899103029036224209922632496500423738811044364277668902562384959215023949950987714699862977612961678908113490910541393330875482767286335483358191701266870367826023337316171990142440170594841643986216997165471644824667553236936148623551417129357022390833995412218084673748238503702607881105943946210711535628005605684934229371124306208220495912116993280525447280640526036601543875536915129866272332192890148922528712883626520796162361541980020418061946753956640946895573093219674496843664727516761230295471477276364364516827170753425714458197811744438521400983953750165905428281598899039447065229356179544143470976203031847257257350887833805364365823171063835824584390853873951440210658982873079436544343828282976926537419543868663909772065892231454742410366459647435233828482654788516201847599348087528795715410372846375249464626791657187778235624196605313366819071281119112466336701407063111249962328814543888629700097812829282221299650379117928572682889226120885912396765066397404175321138589249957014776252718811349710100361936867076634328894208986113383989021573845980978111422617950903481158414622876702520102415789942936688674318982930421845660759285286141011744133357969059976161920345032440556752973757709669094715031562192935876398733134213485511183233750746768828000847615453291161930873139005537405362102553021918565734859736042659033913190118946114933511416046571466709152892856643642116434197384922355513105153828649294299481320155524291170263041074737515782625428825353869157278109014048442597277445682585342448651101176851570597997012973103435511387670692806854395109732834648559623420541592125814437052434193487263148370957632252515817640210547093108487900524548965048483130768122773713583069301818725097243648624322548559593647532839269369143879650341026423243060018861092963737127415666396395589314554854484438471799137415702364723123191863456072340040061312166696713250921480179035991134482241885823170437918153134613888814008212101807317353657580281645291260499758503544840300881285691584398021111528856347624839589290564002351472338461127506324925429791570861032620608964622803136980231656863162528063482739056727102218453151571025292245094886505137332835192121042243115964426037778046396006259700887480012708692042322116910858540042453347549527154826051454221444923426323141147862823284247214120748579197740128548014022299146958143790483967417055391408507499188757330160113678543927028453502752279261853024425798621713498473502721416576210876140969257672144001719294875414612516278452007107306383935442377195068575927013766096126454088779975496438035801884901235697974773481273173320270773678288370400693018321677017428139823239968683942676941902156364037019107438219252726353472305070773776768278790550889030639108351888615006705888863739623948828467306200163889658426259973915639309974886638587750941400665830910296977771347173885713509877619633939845525277967820893045733982507096710057492765673013532006909407724519877550309833560102437127688675834688209574267346254805063407693272071783538465544060721543367911061926182167861811586323343347528782294607868311487508842103427942762099713926580643799642804464748359160018061523017469975870054821184307632636691301207766618275705036530551685980202665985149357639508504131151880198323140325288128213351571238659321990589366507397044953060545833575510495596438886535627819229398900154828037670144221407428400809216756387391279147663246221129358303492248075912648004672715136958464000)
          else
            if y<12 then
              (16840703251596099236548113470531719400587397412183571874795277848852094826548799219920972309441317697092203214870216567109388773639686100797939571095109632, 1340861511020477727087956739688311601246558025152370750220218877403425931014327983003710872957013172133950926769641032900558003711945412145578799176534884787459093071363472045920048155315859444103404547622807069042294218842280766363116562855276710714292621018568141374273782200831958733940859819513006296094685533417375131014001635891442789016275527115222305514352980191725234282812572846067493579888129555250483147038291336312206912840433689464986446394770944362559493382852848234038211063234904924489565432262412635944545111710272480349582974943280732194471807916966915156503638445522993332114260485095702597767450164559172076368862894771957522000503966919020476560344199133270108188415675721437773325807139869011071973499809102596913373145556051940560684121681532679172411408738166816560933483964581332213519992672510791039516954084955663781522939382043413238698603005759870300315309627525663851410024303810133400218072258105258588657843357171934931628889084418604057183720437987458323639135682577237008246879861716295568604780339836010966264482396668650713384012263441133193654884467676389217879435205154408434855062816805869217281161760682173856007129374827493274191923822637929936223228167629582670409977799984507437949826446868219757028676559099367648688730455848605016102824763524495931721532461032597341249027512742596447803320398223782826062608586265509872047051095828339918031546894296228334534764605860441902800923611071331612633547400020630391329325966180009796403700931093073735204236894436512731749790085678130089436110096597637578186269186679514885522244279419828356153651279527423457783062129678030556913796806795223646898045365406550239654074392398644385620750231857119667981681170476946023904267791823863917684541337028915641619202232593511548692964587676263673913647726316766884826143326549963784117986370123785143136917719005916566306372372617002420696823225032370601444729557369149127928636573151890225881836423681663404152682105195378494857539905736206661156955570612924114882284084292684026042485569254028467734836734353095917306969393718675221283231827874263660850569303486912332652750844029182333531831753661194489568226979889776661272635641866855490181912832932431640983373862002526293256820178277015475197664729418742803414346485880464129853348200147040189525798465370921218578915264594785198447564212394355464564864078549186249459320531835704331359866254070904539700512821913193574118935376397907835092505838820134590644617168163528923925513472556073788605309828607393766034594991903650195410098651551525690320639853876711783358037526554618389036229416609911364812043900862697732224478511697144606069812457821890142118017492697201139921737539542298588695069810161528633374616003042995446212925666005548130934002675511766690144977640989699460479588325563053355933602575688384105886546732507886185920416474412736026188605655390935078429430679829128655401177715121792432840326820945202034824352574837604514751444471284477275348194436643777281312377110373402100364899873386508514701786366297338588030581955483848473044243126203803724240710437416226836201608854137898302462228273789765735708434745895454617943774318089005203083440929692994816365674000378966396624414700860679904488850976563479311443720551556875704963874069211256027875393331444597616453358502016012300501790075614352106495427843290488647492512766271832533513094127530249390429193630281786711330578499952131904026564929977046817356455968857926755447215042627392991507606877223632220866121457121601931573292092126501245622522734131541622463070251761137174731780171013672968217493464217804533555813983133607410424068563544106280195845532619671987613223457396726103313391530803003808745623743820529307888013876989035693889973246583885930313898641723994963424595034777878785019352642705500875284494833476567472582099013420151772485640062776062905693608861583368796444749176583491770729780089119582738043031856735802648026691800346338879574904002405041809800112528344763803231685545721318322294340728078454123764955655558387515561023636189827020317953211454818654745943101234881767497445964481779305068638562045403274375022853785301775859986615867015977736084348322932130093165310290504222346653279068442885718595539131570120982800505170987196971516245208179088242797697654985660881252779499961901176729821258206236207778485283024762018982244626466209894278936757770636259818394764146448409058739053691968824811954084671708059608717313740903883451377059692864975857611522032819161113247904189272332982836130328977782752544641657043818193153072584009115445570052485325512203390910261697042312783153124087156222112564802491568820067199737354928739308021016766758496847853511563054620479178782554443244340298824161364599755523697028743341344743926538151196817239361827709428440286020595530104989115563602388276588596355600550021014857558230214403973556710489757035170931083040805550636174714836092933273527638473009065255508183867376713630924487761291175542385090786166689716578645745358429121294487862926757505421955213482546819566667363198389529347236341048378125003879832769558036490960399986638775591177711454795530091060281623270081662198648996460253625252635737594737469736026021758120848525887539990515266251837012006921061476815384292777791129746925099929866665041820246803544715230092493011882823891241525825236761315599233190543015078933581827917715257088497588765370786249634414124410240500246157839086770147162740020021478956554677321010105358262216477440615231095368323981670499501943292793415566053451179394269135393098159093073473543434684291925045724004664978683891604370673786414220940187614904989250890074085543358304989129804948538875974111522660361996559317991882689661865397441141007563120197047244303094981369263097788416864645958688464092122884202462222308841787671681805728599356423981641352920550427532795342574358367571659072158771666302180325775603471762003240674900738823266186372725789134048720299584430812577915705191331294474253394033557224030208)
            else
              (177616305281747875328624245071868412521745803337205979267535374617388958153709129823967182740457610398763973130567682987569237898155985679654896434242788046314702110720, 13753011142402166634628546466361271670867747291140930856132565525417362278783863450749650000154900327632577218456663505634562162943081306263412835332053659698352805401535028037049238823094999658083832602878999923981848733400583595146824888510271853123342599737839830824785285777732981857146139789855530956195924616549608648356216900637981267193021759663135937006000559967731145073807644609197595509332159179822350653638862105786632408664042806114992757681803658975896153764649988331846105841955522553807440433069524116378483607556689419617919547867952879700225509941110864043807812468147559228937335722997263531216728041297804447325063309030669582335902443400757518513145963520019510808010253623306188902202097859478719825282523607249328381971622972710158265389298231621281332404392093362840708922227543007621242315939731324904293023313585649130166353422679209454867890560890300013630947798417980690678542351998243652647288039626766354101609761477921948643183567062514153831041921606489239791205483043506015357100722349294017701760852681209817530765452769740502431667305806821664732049376067634712280109807861053653474483825223579654258695061908471958864397125073915925939181915470280757603889000009905264916417984725982332158400984558397871902823549339580871785855206932282402962978236731241173697219927081124261619363117888972833765427611407038472161332803506710668234487542396687210690285375671752260681274316999887003748280334810944482510437014359981475623880129699779396790667129834948220849655062422706499324979515887378641145868048297443024860058742246151564331322797443342293647421509086491486699008706312448839082730089562466747275233957478259388446876099280876904156837084005263074133452407163518595799817794830983624938586448676843665234237736576434528890711409159694322516820098559025787433590986519589758173425925104223014264898512146689002632558477085949489318707929747595957819888741896262956202076844929895444075490239576843917724609240271904367534941400936740889051481518023135014933934879066660166260468707123441187040165956244824985235741058207235264987658217630906355609487529111342369159233428003040068070666352766506496179113594433036751275902582181716965589617536474114452676788461287444542890332565742169737484946790635772519863897649177868646214297407861133420465767807387917381563758437586165280978884142318118098359175778738237321722481542118849511631944057382843850438048629949094576714569923080931039744328435659889514477512161024339872124211824224433214259012683367643079156976359017347933159275741378443700193032740525440850104149419402087036152829091985272995663557230951869297173849216723572533896273943301984405108902766338456933061241327335550650429718046369590936530672959364927936346584385152109766086959946181558520695322881289075069343345854679498554889618440525003807857055277235794554115195773622025796928513222398439727597047585013737235303678014852986558733785315153383335128341325819065340124278371882606585858468589397586736528423304776801276230393756192761339394425723005236971591109158573741253160736030373321696579519867620437485022425215453730594865714991406620700611443191874729136440288346472363297687808565777930133175592424910220964292059055332180816390213018907769542251529811269652775194030069873008228335786842499136359128121355651700771064342004715542766570826337080612108767748207786540764359100404572197477146011371692867213905173084600217285718832886480570794034239492699787245750487943590146523174470289804110427370563104795804598476686498298097282560169149903846554456911906077860185287696683867777594813640292783192933177680109428080445438937235410983484060886150590279543076625492724529613387178550552195518870488656739321081726745425255469810273809098411124597581742635876065100208533248054240085133108915632774340787780241833471536197586363998837849239247170272733130037488037338015346118009667334610376253288858317229612291212955726375348275215500817169653785333000351581504213542544936059877091196400335138761835534341097388693165482185128226134291062774408002296061633669189594823505674225484825730129640698958932769583370079178986507028124854194998577961100996179333813055966339543946365711185910541540048204050625226637814794972118118116823790451336834549723691387100301003957526459213271391679857596092566028901764276757906118380628172613647154171826840519683757828920867060122130858967273393561217827299154901634209282081017077048200665093236719000191859996095595996803144348145772594933793754606831752407260980904778157224745292729845369655118164284807010319288784263229445617591956312557909489238521036048740095182765893669745319099351901228313442384696909456499944570167648866996299397437361604343065523066782539050338530743359324929617677215737059764073524636224849391856156715691279606783617758701612993267236448230353838540829055424509356621514642740468061090438623534385022666558403354358478051240403861821566214876945038328386442407409846798131841846264922498162530179095994154042100440525823117051812270495212901011818726732106705819403722788993135133373635798982256645329326061102462488160409242209742169203342643756946462299269849297309329365216017910037894810651638660058474311544829866389079267210096709125695416915359595170342400250455543063407467370421161567102224190205910937946234827507132209104656707183931160515531192740522820539864350283611538832069071834081888718799362522748346803242025282864243240730848069200395920314687150194057545057536843791496947585445221554059285857618683794687287204921694354506002761773544855078247859727428260315604134278985970897586027621115455759285698784633273503851059666274532159159466414038970766894854446908663105526294152159159813100616726919739135805580123039199728574896718879900924090746336173855153414455257547510702335583297510241038681694475667899672960562222463231997673365525450886636610922860131434195341212977192593674902572124327051414998293460902951280593274018581054864253476879469608531274249325755728286129260014982913812383821249054713242084464339768778075045873826667343113406592446917186867117314856221081986145163280597721024960554299134260154520382632842311002817182709667948056995137775042591222021770010006292624423518946712621500403977098150849544192)
        else
          if y<15 then
            if y<14 then
              (1562202665483816205404663590919143820937984057895497362056946193359839024780938913992125765265718455277112144985594010992309332277353567340093256226711339060877959885508044067569664, 22165658299082501860867086358961682844597683015136542184155776026951716997341097829059545703144888869239206677586188923255533754318404993471388279820423488860623538985150074853832485700270619454275147002572684197779060315807136830950877918113223413781279818646301446930676591400859922620185442259840497620779148966155497570019887085282340960818461697725851635126201146477267890539530001611888763373753529784154064968332654592427411284977049889770194881837178503034852858555236195632602618536814660650423754911061889973804469698800463145381358796353470896027715104698773005368195494652079652556088936180290317279754141082407009581156422083940245997718726907503703466194564742736876873246503317548896233238343935071239680274719283878287093087841215482229039113969479687210005804063500099443048457350740885460170595465721725249164400086254446876720541494974319903480485312654955541812823203468507578079809841173665732750859407542402670266143432019727768931590316219199358015507307746475488530954561553235482099491426786940286939906646875090058440442839233328973905956348647308496491659821609186739863666732512161902308780626217948746234484754015145785160063617141664893796196563149336119653587330914440860878618927842739943950248112030250082955452217228044808382980065264465316954046932368750797452429141578020337806124464064266459119523403925030518198699544275629633519241605986330457049728150111091057162502633460423623461387069358937940930323829567802004465050896646781689934144777927402295978634551489299931001474273942059370392646577225882458015474202487600554191452334056526662958619962933635240383845862407010301720503135004167164211827586539416146642007875177451496281884971817352416246502137051306689549888905029752265787434036498882354513288616871220471831832428767944537267658037744018295496084445886039489906468132304533261524445568054167074870164933906735840396450397772835872044990840536325822551836039521480517303396516333715260403732952079308005101043097045802104566061582935138411049233042031060488234570372278480502415178890060766636409976220866162484902911009507818870153390679088525623773281393552662019245295670134150881856815623428673443974728751990957432342336872303788287249647129118576913620132166836411046284223646209187119757317627826108952672439998466259129834654331683158273172694840623213972173229206827789983721021968814272935607746949631736986932433659307228931121717880308221633752106498571401095491711695243982584277593532859314395772632362062399006946678060181939151791833902460447986780609717748945645915065898022279411207634342968700254045463444077567135567530138410351016073884488832073799167440713882516848879769808360317983813523618784698851078795883778645587342188486620080368870511695332141182758886783910485051971975091543138113200061381358767707900143802232816171659692511762633037208866959102028627287059457409523254149431390933824162199463328699152846901415431106649726962278982533621793636751210109373210173158174356792826630767599644966902002485689549214223317146505116707553453330848190252143347503995673033561686846370002804098578069462936390358729573232888724084992086684033061083781942110451958073136090704491542318674447695551228430256261537081497720735648732865906288424586405590015606452754181582969010510687102082964820541076337652140369361706876499508134324966914561827999676032993892660692370849536925379726730705466734298249365677695389474134424841610063691564531578384265964414882650118275284838467482961053866878378953922765288781922134070226128969642064575190635196576090033597385631098529471479046750748378119118023765401168944209738446226014532608283055316303099555284407387343390153370550257949242093749758448229609349443882996527926178655054719958324714994959022906606474100243620639870364026908817469070717048668828348047663411538705890923943077648806268831247381495876088693782268438610299453013368495268212629464725321796583809487945758552559926244700746107158114815642930008836544702393064512833278595793516760832888133954683363503465670089360467581247486052168974870735725679921967057026225920823356564355190209689410925095024247334639233389387860422484147084981489630820940607721463795487882532698324524805196190266599205724579626082343860756635293027364706986516402416221871784328517309581143716769468679916396461606356480598310150282891988422923885544068578886900773257009081918891421726388826221951691983814042340960933314261124851780515019642345127732515780739904327324730744698743669778457362246180328027973978848450784176490957316449347711985691566178010310246772664739854744924143918403448813427177081067639729311401352155631119820791588081595555670466153709519698760215503496193028720049111297197127987701569719920344803476660269018507987788591315057304367559083919317876349248252251884190717313504342498238338483331177322244829003223350848550677470427852029373102106205640643219007675198202469944021450218860424316566060067024426014444833326225654059922883112400181495316871062396975695932695865106692614679788805942044991940295957867874872528970675414584867094112889850749869133840415603699001468106670007490830046165896919080800111160268326378838502021492505530897218147369695952875604180321349124116884288160444745974483789645739271647472346500164880009914910878608286928725398016363368769787330286950524907119004219664414946071357556560070895077186467863462741438177250320627236531212348419813775961491706175966414823211770887089490628368565525710921898388479882105910854948325801453148248195149806184826073263985091149476058592421201682612291396219069141383319545602826956256999230114898373079754361787981242594940623034159995500749641593623914018682839537809181797921997165443810172817795954668707729245873017049763633246511423307309655970226817870811073010044356252504198059795769593099453313977236625614502647220749553714779601688017715297855816258053415600316028879580070775614598597782867357969316069811566369299470010054386909984955121306924302350118297618142652626902923653723746400248352236398351004242243106399056376998245880643422543728794762923778043754447252762524150561499021655194368348959448049510936169272370276279410398502494826002171916149606301206642830402637637020678049203595974462126072600353626663985389030479843690870301279401407929885107834418550809901991459187461969261004987525333905628092002105521484482722763342799136976509035192730930882072504378771772856657658086892995167404350677519035521205948181004255687745634726370366882094177181918435816634707797250185257056891617269577562985511997449051082139269599530789067679695819185724751045098260484063232)
            else
              (13742385156143414336333682081017403704149282793082270779404707077617341695437857804486209304625014964435039296932906048859390306697634676314081880921702864066694736965348131112743608324108320768, 38879467172966566725743250517953212771065190312506329377847041487046408507165951977076158418970178117608180734737773148368196329274870267772891796770096110048614894155021204655582562635796048982509481458978445771837704319498277826734033796133668527153030875571636391247467355407829491071850839411719356028223124450091554291166792466939668835903878897587561199386618707998772946899914614983051834122532946990466165538356983869902121054082855278107496483992522514964296543490076741892028332745102703810763316515761796390148169783491205140246455655035206211285980751283481028617113770975364402802784162515769103609472822108944557687951002729868502126854545873721384263756334013707817209173997285241971595228653053719718729273298866486751510937985919161328388781673440084776966076913729727925486805635039979876469676533493781606018673736882565407761249456775730826649787504833555932923239855292639369778771820447852645390899246208969417035637768804752390264697265660976419665997039631500642030822859343000512249444572366764097921064779919731973005043811220898008617286704333313500854170587242391154839411054171291964022837219571787071853336092180797267354078174383433029946508604890223002552600599502465947457480663960451314012076409271579781876683066127534290507349786516159237478028275004814982066162603805541725913747185701934686175913104234042867880965997253863224071060619929464198776556293319858205199176531685251479424422206948366756467269853791747676906555753293385745083514053128800014122981830545903270996138949125497360519784214427139485751692589914031698442190443988367417373790061903432354477116425896019693514774967281125722189512095703514449686826852875115769974441977594878797389686823204412839233393902428132030130021327323216007414273190826066427577891423668104986090014657014756916767915486324612774236252805806072595405018028271176454136866437428517985262447546156495487654385361843321453437077553403188575871378583692947301454761909436807770691207420243030547110284695707913117625334504469749653488440997290117334376889726885066707802723154773811544916253423038761464069972701323576770081218922225216412296656327040638002397367624477224835361665411978398745765080927968699430018107327864373617087315355357167375572874857734204091783679789413315647082009481674746926061192512610834390158498022713687150566544446299366806134734799243905953109194856358382488211785454699314651863685321736136061323906838211594341616536992822715265269446704953738528028123033023075355269111815183419392456047255599511045362957820938547652395104112841477091552308227687170400178248120863314778492321452333713472627569754589854045243643888254396395180244132534775410870848512423903961422880995107801600732448770907627211013877293803506687723515513410003019815586165771818140051563224854484658071122696834791005049779828666877827322088130495982173951243610651671912510104617043916839583706330613425443568869274925027917993909763104797277163992970101029654937397305152858093196973399431227110172778480109416169264834486302144209234780510351830449348674557353509989330808171376680230521212332891826962638388445180168723875116650617060948197020256566749440767047444376948479365861359919755576747150835558973596598648057558220916045867193595692586483427235326842098847965225181950072950890560750716679297859715955376428907712993901248047253109380011115456550676702643594851641826723973570120281545181290477377869830565635409975460512743845969782013775920174194300100246335246185032311144749980584256993530305305678064941057279259503119894417389278919167290534665736684364073223741914722065005916132500147583407636339770434839765479818904521326563217008608977698466172496622877510122418485415452015533560544036179592455795604295650409929974956831056854379609388899989977556142839470634242128111909530353182874739591856248003427041692426438793273262466108570534161796949839782656224288981122348724366993658126802314969353092639059572268951406864999933484503263393425969054410902602823631590117246826843659795579239403223754245958189870511990038976605098174433330726892075329923516033002016114599343661076876807974955269245720580371695722677190923792077895629151492325468897475839794074945411568196067057387359064167495856109068850576587767649454040427613516499920986882670962904059173271457783750277934985413137438687197715905834312411952593443064136044797617505966748670222136052645576074055828519062728857746751557016575332194428337765572293634254111837003653529148604664656064137965115909741555128476221993947778797199450775361322637333175541441008053227127039164977971594142572834214664741221393993631117983004122624412278909620990221285866947854277287488995890695106975017545090920732035829436702788963113141423511947365170785437282085274982967371757093676802420739026374209178509133119103984418308697474611860235684667278473617460667082317787916826761645898290174099406563469646625515740431925939745220469926441334035822035605362314066091197666181331009739903661689759294875754195652800554025116685367296368933256507970939646965849104744267807795206416955829675628406248723568413053284658574758062759238593566233493791765678007694834781372740697994442883345982206830264704334384952501718237220192213284645293620182792692872693064569282587299005369515268475203250598983236804745284224457376831786524682201056880286870733246750729839238774127495675953799623871395267338079524073225886418248586878468484798904291561467544538929043448937954008198056883538759985548727173610893551994677711635711241855411090930084838804710657273903979678520419996573109249309971965046482183730450462662452670326388926017876713486293139533431915801396543537547802368184380694729394115770021010033586606284611315157612257139001746364923522787313176455681263975478301686225479500912395427750679923770520772645837525155500773393180342384189040193556711047039227735955175006444352584364699847817423794252468566262007897107381937124958929880872609096269060673063482944596610508317041108004364886747356110894969306591929114755716000819246114164794222565675536296551591356828046702456019788041473908134457099456072822439750219419428982476702404309983372475562922935142790987458645808789316536814147676853077827585795439395473329470246363199223481984905640002758027508397682293703299394762454738641579996255788066580343704065802317307082381146321527991130780195885077040745769664308959981127748743953447873012831972962782010779876884600928761678209894006606567308445111372321006371571303704649634588043491796307077610926853680978039701697527191156296024071101978662185786048094382826259384668652244140499567248858034862564016036979940613355118526783225558793228412036471916450678130107340913876828834448631871691322442070953689140757833758601761758992047964190013272534787268330014802930884375892058984696851105908497617379891541792067114697277323035930450735447866393962269062465427983040512)
          else
            if y<16 then
              (140944971293431941669010673480672237528799251705795827624189977096096377115035649630121463806898119795358140928466513763838008276528440872346418853077338633708660323546496708698345533722945936051177487204352, 1023755976795410998638823422850572169611808576054895885853474238488335426991155415165197992173516175774208735180997222144726279829404151050382636085635134624707255180819549950373062977308535839754944630157165581678103603280813062988255900591965769336780411042451189089122509663985642062745197692271316869506972406886154224363548232889853098747130539014858284599772677050974156089192504583987673937253958101712197805529238160663735434529839979442387458102059161122222667964188473908663266478327893687917875426204266231493798260937170021416346344432331934533852281859136962259786875743399684083576409335778177619970536740221351854979123897670013638851200289323347982677712744512991062553481272714632942622401305123755893914754672658068411742732464396493474430634234404450918928056815750500051100920700760503659939896583565236578447086517464933213472127424670207727622679918429047387214490861010777979973940893523957961617772316686886765066722690665252045745359850224342361493836987914451851824927717725872393448978891092728829803185569920304405829406092836581323467972184343488541148516274704318169108704844834329995153647306200101798698355148338011575441539626856876573776281320871291802608420404766042351974655794510811663946545689645926272325080606762527836960160015439503446556982101534126379220581188379735758018631435273670982451348379235838442796938386266863124276926792647384551173314222612704123769967716361459137815248121858419976274978548330289362544433559516501074794856869597890511806924308418265295029400975348649988741025193232454506883313516171335069644805004827317356308368052612403481456827078410622862629368819462507688528260263297372979258474348029903163595706421780821952432675228464174383653946402778650290622905553852424385768490548019309965113175636612651553182288988760124592867936932305862459988833992963264145154268121454567113607236447556335890264576189995845329166658472700852481024173148844090316550886361218093858852736330163706249608275917597885468047578011849331574348912716698964317538579204924613574440131344884754727890312156098352678309311310337125272068257353114920447939043389401375804821324721277507016556014262723783817903418262531333412301012415486758062526723224391969412276273805087164764792213321454398028943953274682226667772412642722878332820072830766106545257000007670456354041063955032969417932751908996865784461811358681017752385340346701302189595044871786014108297508046150835028611725809371474383411415824709116544898232304906575517421822349831981035514302392572804725453894094820797914531106231957311234830278516248305653930743227485146067629958628358566196060594722189505715485487808191732874762188919542736370531992465224244699290050730456786738289805373515990510512061778636384174576866395064454452355721660937878077161867853892464526502578043211581777163819522045631149706923359399838155574182070478138136964147767106705608164710350012471435697555124148693021872403899610417719571666180982663444738729809124088660136250868490979495956761166867759129464358530551194402699164881910535066822395271303410852672410482058977210410215585284725805247420479164267185504142384511073558044086725143260202801796292463114855831699638138793934929655073626179434064008982947950207474505651130623966920638978249280114288461213690399295621919780617874231960408367355155201542010693476545666664620825820902505194373412302085245698487865075528699977112656593694104011467239338271851281774621283148283268108765053738559655145660479125514611529752560886947896201044800704721777811778268837822341672605884929389747629645774883890008670408167971906603579906136551531821269980016304947668583281371283906570962273456281726579807701027227873728469123427138278446956587024841620442257443871133442461706594342244187816064943715993277040306947084970119662109703061905900239470202227571802120654462406018258202054699231121448801483605357451635273229594262423109381746981421827739846907965928660257675197333815455321976768228574317903063774175900054126390017985744191116018372006502786152643736742652540003848641376713923026347723129593082920376214034277721755203483924618553875627612182509088647705900138056999313334029627410196391408130697281325819439617165329397050327382670473259497715738307904737683525319030332444424793631559489162048460631687424353242976248720392559536417369753017257854107924817163545690652156813183489981635846462427196343819997796505403559235482047283447192512758971274515622120668063492480206421822720570290698498019687736899018392378233858637520666753671885727204436560350438134411592889912593559532339363993209604302075817625420824298264475727909413019444611527077264707603722605330609372367695132126554292247721586143675480242230737718874185191768824043392076315339266454128986609913227514206513962569260390346989978210924869197626910232020573315703648657878404234269912706976193398317646368182876312937480316959132344146019583325656451047449508956430559821658058152005341026624017294371164452641388071667941222127487848886239716237728931301541928326436308861124587254150310927656015992300189349114393786849929455285163479598101722166415202412620449456306235322908949753686143440698473631503969169374126566411107517006239615287631618988647878968709941222468585848844874975114160298307338434036347301406926457690583093224987229010219595614797814208969234685072312429172773623698836431414706274461914315557427556764477222333810418518611856291425313986916872815330246897622142680274625360780844178810584811444891685406385363665093045547443871258657725220627666098848351175756991904462902014229571356101863212948158921865186393802729177402564397061892149086680378018842807783965157723790609987783223610746853662573156851882587649894130738392034125324177110656865811940934683846821759812185148535944236000153964054433156244252230692347700170960423487773464292384028506792310345440842857871946227268802809458970911189364265210972423257898332794752634177875141996513191837123129931819698608044735577091497094343209512368346438562537372936050288357137645257207670877775544494136793682925100187166035312790784084989521254785857364405686699370605112618799243541170231754158319836604000234521524113545619370971728084093229223572307712248023562156541983607763127062657404895230027438229014204434812953525009846496150165963219514126790413243233300235491922864223155931056045920361354653610255846729872302039573506181983194869999137432044831245118550741304508925146283905647701185114149755380449446575204591960230730022150851374310952099603770631264825252920083138649348946062267907755285105231609574726170429607256898609541112777436825196784942210150403601365567648960946053125376073429937264841856267721731457435044988349219002346930841589177979401998234123736232474840631789733910066177854105643459737633601078108453835865667860082544439530434557561972073454811750547756050877069793270397396910157888144263113498396813750001311364678776420965647135513984903663755478715949433538576942814734120278291028403250470126309673711007180471884051854164080608957378714228606358411058221800603452556243481745331484785337082383178397209925420134364608852023339676380094376534734455751012155978044785763328244524437957910249799275232886784)
            else
              if y<17 then
                (1592767161582751544448536510627552430587085390534848081352764725777086150812339789846298258805366025752390051894818307335684508381340588501092558899011525428816830648341459046296737848050354474264957908321346451966263296, 354549907495999397246896198745081751565112475216492522291743382091571688208587322979751195082379454616562238640090469730659219281199448501175033620109794818551514063338532422893017124324671500509100644550469006471143444310866570284003914848462678026405067515925146038136996583037414710308217605608261485938853463191724600568416508970592094530408892826274094425170036772524368317271644189312717322985986173300501711233356146078847523375282369684606360036115635553569197435623024507575925987488381620336310312552071450295563536079232258326068646775897019796058956434023711027272451825572376211262354766241034483165304664338038802269392289476024203541183991534447391947369618976868205516935045462848560369730729810787776308764440719490581590565264793960537909473992508196447537997862444839161745040841549609150141939261325097005905076802571822986706121964351373725312620930874505741893106645691894649264229015067216192917135371366833780477986659995426381342534215101272240462430533145176534796311540511857601922469562496027089968868204832646776211367443587643312325482861918890588617319724120451436522486594990543054111674509192863705492387000766229048708460808590765987072238326836690835513231192353643597476133987914467085959173035754586497195831133634975810659100274103110230970141852131966085731808325908231939578740315502473852293189618312787666061020187605044887410973964670076099051811318015635516759059927300014293758640738029627651426967985573303923126417264425507148340139049410627418843313280132560976439576311332240774110908983475165056502146747642592733719493917506471191377749891824990003263200462565385683001838252181831593768802413663237361794754552487852708761382637893675833043495802008856285651839821088112743970310121085971415231851050841225514518332021214149778514919380441542762223151739467741377998580678857304985431230798889301682475151283318628896205081028522141860960795468823244406809545193796286432703249755861777402913315082363052185451227196154909529226121522694913626840481264795695436859993773239935655235887914383989588360005416496303022465089269040870276093855054329169771963731233714034209710169390342660566047740798708277401043177783042992331029074791444917297749940897543289215893227297365658773990785642452015004816538473579777558109616280752040727135570669460083554844866669264547277362789325327536701573508473424706324326020677460723054151493187504855603396546707174363486347035362296654280801992480812759212350539633023503868593442770079030650788654057325196953078710718816769088134412002645918087009230233960569788888403899022534124658010221117340781343665196121905828635927176105905083447038477691237738652472507476615995378061617104903355051386570009473071991475175973615777351941296388329243324240288214125957464435066819842698095354484690329894154763737897223481252684403225782202644510328963585085339625575803236982472375323458394674185307430082787695376187699889096318244077505810469511167437448573026666277594852612433611173545745395789472424075071703132579899263433804966150235831954091663820060670292508257036451883901476321787444367741299086969078976204753440973310030545710905174190703021465894176674498464420815817369830793823910271272837213578267817578596192956669469032441839395014918379843333604615630909105085073992597020100846345537010754242776714774214130556445128198370286189669421845706130128079109323590497911704496478536427988200941218891392508720025008446217952115564309670400470243852548908779388592013091576353216315899428969077911458742456545057200744968087138767838146703415635140602804990064915158802836529675478537606537422859623691878617259944358697859464069335115471914363994367683376589433196319637339636707444614331625430134726223757900210167269972943701340893895043962164478503120352874648575935313670090957341553384010050168639830936257471372530934510874782615035497913800250956161395937577996461789316052528975339827140132671030087402621770416671639564981311626558369355954650637827585511887972798629316401702646468540682610930329544312699056833303302257625290508311906317272852410815091765406661115650539164953100921133122295482758593341553728611649045450172451728746926005799241262769265690128800175278290999359481562483734391717801973693023270698394193742416250765666372713728527570004350477679577326553578745486483992092219817843017702499856825431750383587541992705557833795882847915235502873486521490239563852048734278238547166567876274621574392130106643930132974155696364655492127290047580938096959010713694088415567766407758206059286179356702632585355659667653235567606101945122824678211124886517034578835523706201462974439042381127085987353611855166427768782317880400068464259344972700215521260768396714166420877749229895333030408909527111544900895217687152527320610718086974843666679085757334730199645405312786195765615884566601714151586936925503728440828598919682267276398827077839040438706048420960460841665525898652291263567255418424002345700488528014250828705432595396450042258573582074192627996274744994825116689098403816991700032281534881599281387853284690841093984334955538226998193118202114279416862657418732194902256024564367852650293364305882377575261606891739265966982750998104196031344995944118505025407470474000484199072178032754842446695528612250567987719476592077181894287204416505710170860648603067196313889604521835515210182416827365680595412529789101770893801911677596310888810363362334756119479468149296809617352455357467407387524712627814368516419146608651773359562355167470832473617231139394811539667335354946735820271980045101447953759348520298444223642064062840865738802202301673460329289961640968856968512650621507243092695810181555595988589140533004982301794611803369454329801660273084748863816649596026369869249309447772906106673153879707701657432365747889049568144422036622639137809788268659980591444091278783859148719297275589784916282925499584748856712111657945630414740748843498134311050435712676970813242852541865362035209778224751497611896974452057101602357220959557880831982163553569802397161020965917483254298878347367183687268621117665885936951107578759138847039445735018011844212173969388423596936015868171344987207365452971988167754092435030402528518478182640347792669640686161388182892974579671106022302073537840863952376341681688597273540632463101461603457049759702774225827877451481930544907151344019898116119782978392186053047936065152640156959032101802664246317357887009856459729070880657841830800657894310666418472602250595798546330557307087309275540560701759908528137666213361257315886467387108430039226158439045833896665578193461378840454260989626511331651556632348258922360302618283133643718398489435315268872045377689643704338767140703575163392210712874599611235235575333688826101976245154871986672212004322820540338310161420202896376142076235179540883581581602045892723063084152096332884826153059264380547089048801055285791499247582078487873898573886330986152118535920717786341147414043862133064483337247318237784759052896070734504356000010622348526188735494683946292117949038560117219065469695302148532967233667232483540846226594174651790566155072402211948270457094080319937610224203470714245898161091905644792588769658582567535909347056404802217255187032387359105701943765779917108422142573490390095530356975119254790447236898730162477871171669099978250519094970213797895850358652958309764482298584174426569198187002679926617692869467569135445247193677748520432352798310054802224396509312778921182133737234325217783637484620692001045086381778727392190969703175211636099515653640068960162624307200)
              else
                (12481865170011191898990433001388949788563818369994026156042187464637424318809406819050724234111783558089758725401756247691451466531854800082230313097661894527282908301596079686433526898930124968752444569910978693183542941719297523712, 2633076966826865882691121766479570638925889634482843753459864259288957867889757260707368470379907595669930691796742595111925318429092105567666803072142654486206980132716646788414912932449885028389863438835654591699174480046779768337747563412561227042148090287352554672107843428595944033488199906609346397412659697572364253184889013457767414157806091010565687715438684542653909048185949320441539807480177810525587675539066862832495715304853511082750860602128354637619156773117319660864494187635019760513412798308804306500138256766521974373082840407497816393297369317964671597512479952677527814123529707318187401604254566902228496803883528882866254209981419467049644016140011744581364032800732511391322994376843825997674055757692808627629290874146699222079175119297723198800281610698831083385567096783184548651665218958245376667117989134078294877609712477398009368117070009182236686670077649161590210668576097978055478665174109272520547207786235610767149371450402683243756805690161682631208113940413723404714349369987981664171171605333405696859593993627205630412094749449543405433835018927303884547087643792373033410987498796083671235504525385227426858969535258486145209355804216793987587103348166962434105695162335023809319362193432326520344672119598727084438043597313309422128611248806003597311132317326419465318705197587562193636736050247064715986406592053130915867294908362612540688112531199741216392803248215417930504893996221840626960097019836655719450662875974659770568972850209188651964123295819006719179094591293548763639879920251924008763179921656006254716960100640664797972801207242622700290797978969430343435129864840357011903346575738918447329482620028435146970451189823837703423657133027073329464006528286807331680958346592314919960036394268360366363713209484541184776908985604247273188925611993538220253001440485778677891151401172357580498868326787759823682904206048782824636309966307941340230479362472443663368634552316324670942272085689449087068603086562317552985153221736576239735667125344659917645714216911106288465724432496927370078296455301064137248107081940304717239660870502969489985929006195569414610275863370819624468071613577318022911482296434455937798033298181801338538936531333787501538673299351643659866610347181343049236012648357458396030746207753513397703512592352570208482323392730125152818816658249497043918547385831106068036396082695104787276330268118611746109642825889420749751088177878372142923955127409359771558649816550112162321644797825762903365723273439573252180018341009055827825461636730197980474618141851879087887665192943996904234777079326214233869962190372780074382679906398167572560580798035487412506010786219806572318229317572605948395897104056011708741150075348638101600983400431229293485130844611241005879755520588716492965009117948605357285995573562098961496985024080253234781655615857589443437647179890551628562005015254798034281815113362957990574106845944314645414411575607079470344112517257040175718812018528100121742369354622561313295542715276853434626329217626515748100473053484434184344792862468849879096507764479352898903389911342877558079406106258643925436189002777516208491714329070736997402600466628890886103870168844572095124223106866522644378831254426787881068665046202003252580780911833900787042571206854888549971093772731146892723518790350313537805254466853552420023920463475626041259589227866523484797043193609993586007439344531120692207371138903109500069793762231589796192069765546983189174753101245520187589109153094207461218391780730159292092117851455094549938924740431797119612387285828748046652654087202889572336248413051436469147727948832715416811717552094720036910661870810227340652460110766807477229194381659079875788017461995649038668294585761684247589247153110872024402170898584848055404124673015550587288792862630498838571497179375124110621465944050131767094284530213668122526919443746431632509025701919953743481788053216052359549752544122389229309700413683868661351055496762506992522746101299837305484498155845950408710915319306603076641505419599679881966583573086649194221285791542523850826781568713963584230664912208397062455599725618511553249666767417910760310849870428155713629562712901532766411291138515300641508283505573743493203226839739994595868529649151215368949183809178897094944173531894160236295816158267934347598677536440804360644580663746314749298547808763696694075178830794519096399297740366104456561124077533944683443934233211226090141708898510260859068585475086605425775830654316442020483710069921934415661749148254529477662727343867942156989901269294594207162192380946375114821165257203075689383803463895186335173078301279986168236807991626819856071583900028966164896007694166574719781953227203395235312122801935613975878772909840441505084020694600253746392045703681297211623532000834383048491967686673974835902338547785781487137664742234966399586807507146758316711507279025910316836789390086651907464445462959926387751819237415490357821279672780492055615049424904940115498257766353234228682028306957757044441151758875343774780101497045424456320826489076019081428268970157327502815544603813605054280333817532466147922466567958683624028591708082879618159299546359858859582866305110072355707953964480208002966479604261434410394908789162598604773556510988878569238938400826354321348351304516608555544764328571026250799142847299110694001591558441695918913229256843403453604570158780167153298579702420931006117970136093732810921713032886457340925301931781018712938094202814244726278001133705435124506783490516937986178231974196618711766700590525398731905300073742041413355174660420849601751471139949255228259108161526962878752747135107835614416880467970328710793925414349834896665287289236729426557937650249907047026957398020792153126979620529460583241584346608735053477072285334672448224319625095448448076149410169935371463520101706879888152982142339064468603279401404517589327619904907611274048870974094069155222929282874290181224123906831907964020932606738361208456194135027622369222052513163473342923626103462500674083037396822701952542570356113114965201857474369306334225174208295650180210725434713640073477956372632166266481889385923268433192065401513024032019536207865017584159145257606865237150640414904606523266807545191490363685055177839555661152779220764967975436890529990970561423460329434195465668969097025846808647413351696418981763709252158822370290159742570511237601844224589432263363004411280203128184574102272229478225626348661941592693218077188192251813421892511555020615099049062613058522336453852873494175285635940613265891692579616922370602594855775254101447743005714449200230480685963813859766042471768725790200682845003033128124573062875380277075386746207679976371861538455181326314981267019761251212139707812204077842431837773329831811059675024636108137443197079415293106439461092530938318028600761477429966591811533135862026375763562197378664970926092080765407879388803037333136918002761701823076324752968628250331469591236177070194234211794954557796819139922806172044282558615539055254399857373784332740776830043427128103024967414664972798220264254001893778880087927762180404583562181171235261793936695336188484754223209998981174204061687512159033709303715534319696671878403831457833918137007213643754971354953280396111807086841187816472388127361636247195745253087955463448000225431152370361673097694778554774429755317143240006119352762218016090246739930603715323333145673846975359746331830345282610859161521764955846804029649912562685577448798220692244466978575626496382293043111163919777647721258514545642387331288250990276177850335548637254996706737603420873160416539528926328282638643142980401620465382260398139767963646315610655589355688757153245097421348452917728720237285756649214092377663460139306125414458269865296969915189094456261815219127542703384533732090870799232789984824607840902813197261193001143954464309248)
    else
      if y<27 then
        if y<22 then
          if y<20 then
            if y<19 then
              (27855059829761124774646915996588287604950703913370248896353145359553705501430569275306993051120505289048327660752036809371339759479588490954968018043794780183040434740649168925678475146062814861871783300434015480425591195057199333433606082265088, 43810106112528505025220676697876129534603156399085695080606808884425868934418565346237287553110252063435635030450843473321119171172900856852255029141937927493174766205623430723704226140012251353691801638976181431115445184556060941529721010767980412822802770996868236939518742275085170062015749390617471056436998167480273194990872442439456869885769758104881845527317847141944279405514465531590426170662755685244306552237221525571995815050296371596202149974407496038477576572404383834264497255729835467079085930228226200908202067118180679419168650994800217584684553312405467441730088508758650960803831976731240424006182804604307544133052707606739035737576261623990374056037928876569044815007597400646845305090463108331837523263315150732753728299454219222505528735524606509149949940922496920297589969837837429267963712784376909998102753466975244668491079547676623608553028798177937359571348335371909003047657912141615376408188139481836275947536280794892432691561109157407835986333107475918722711107220572410876887281293757114735180892356149729019889196186425896142056944722367382832202193677270861751804219714683791550395552089098583780405241107592464156076641488836340167949486104212532492240830549254274876566477544788276823768859307360388850455881585476255630154880594447536009190472761741834075681947236914095816642462188734400527744031331388967409031919444977588672486730224148640283926823819248944817258691364486452189680898646258000904516506754736010249161062859417087241073658652247502536299031337674781109216402925824700324516500485844431188667913201517290681830105234431526285363118950446694987325438874724075493383105951009511516855993644411955496431307090000737576822493730248427705898628407789277310512586016825313369371860779182787366634700204403524523145520700417328905186315316418579553066109645375138651205811643079693673978414320696438208156889240372860505079585587385744835490904644260310519000722647614342036073928724111539919604552797869413857305683261003547592450306466682952986174084913049966559737216351099911692639411310659032984680032582077537287148739866286240717685796889962694792673443512911718185644270227095992649178823351299852952279995685002793408206270920758504116848699405799248541347210794965906208765957181537058757113976053304294433481969923775513299037097342438707816212099219294089946520210298337599457160889496722872155122203399946606479915486235587106342409466601951481442386820387260252204521365748935306095664452890099482554543972605420598133840375063265514046447749674021968287065669968138593685384341197182067763245657033055090508699242821355655881125081921759740361018258502883924861842997048616399424203203152247263370964405929011931555147560920766183972429090106683383988647236046327422941522528451670001634915052832519938050184062173773921460194537376811467045358406955841109291818776154030268325177347193935801655486526235494297585218068924781751035322697819295285207860797901549019270741645396460500979767635032401121844344669812637083659669363675326882133893852335139886466864242742559307017313651474007927246607024498314237006610801646932323227454855544444595160399492433870498923711028179930283313996841328999336161787923203494593353532581935895116827379039046762756397083631565129730105821678494326564765487004012619715694383597399818545089283102507616166891809816472815295509605207151405214218248683733100561297912330923516947395202341272600175533160149127583280532761637649372829281358663466114864290404161259544337148842226626849080917650335879897089585405347769732000371396354172735679660883986304902606578531860703980426186390491416614671220944415441430063454251068336290234466627695728926480234700143847640080507183282098567708677669158504532526565672040979103801683775118745952857931515601063895276279968409143857323662560435596594114719870793482120876574325995082675428151975999490458434481818145985673957469315101126624139839695663643820175601623675808184740880245606891224550098788354350698471939998438770753106183596765300399397102399983926356276642165504722763839423747997748077988811213114192637557209765728967985788271510461528408544082413530537119422558843601604779879734785375243037616923857030483915757806702709133725539733759686579656502854164351150538082884431187441262674695927799838579160291890155047718825444715638634670292020836427308303810726966357808125116676442105688110583336110242937641066303538014873397847443336711162229245067272487838720679892740178176850990501627632175031749683009019975283935309571681336393117995081937025156241375361209681021118113078437692855335252249196715969119028206307901237414558428996750801037342124014216095453913020160863203439993284505184999698853361914714965153753956286928904041412845988785488833962173767780705825699700992847687166538097994401775980157923324296407524340463108561701215034589213485982229349965808819805535647537942620462181256478608286116235023061998365413010458283826054177039592704446506349943973528571641797029141936087182951524936071013847462530567164432321452563234660485067742995216487619814754299801786506252613918789032915996478459443035325856590411149543286426641904379379766448658829105799529767870860982032132588836761203719951252971812562061163212391885371176144595909485829861483406384795507638282783315222001315132745379849994836938470789218296553045278424979928699444187415736062988083970456827511886751714719411559076562923153689324693532724747104542427162911639984514312245881520648962984050984829948091893443914331494505956214687444024306876094394929055019951285318915508192041979119260894998929842084915865004679700915576540066190360892245741049652565048764136784026644077789597998588268438486937357955071985792967641810975716404954903025558629870346591003212253663924497099370122229062051262204603853687593043252328590077623147595594950333850572595817804776077122651917807970972131748167141840155881062297281799277205709142548145961422000159667996483942323147623997711180275460819205383146935676659438482989398352301132686304132676991857758250460758877670807306188763574817398403095823757238556421197506804519992000862316269378232766525013201330329411623748048417577747028839273016353239264050478957615274720036935252717432369373351964745943829631995399676683577370380942951936289379206601488664634549436750840858426636876326364444158506254058270183108995929324802977359738602359142300870829338366538130556191054876100869459508811626146827648294509085853411304673277283827815249053113381123754357172463288278841207422791915391568603883911246722437314728180214273174009532246854843844355152391902311144923828619926557419330415368631286656284018521686815698208626968660932559421346674404045226458385970554510227806609210568365342286075988375509242674295481673909267457423327931266808652453402201064554481724981210179053086321051368800930512964961580195714866970449573782245590808449092162465840129322008624811786643050749870643459358397126989622891567247604894951863408897454345363195719073767413365251962145778932979197710588840582357654115366752229221393502523400539651580452253600260999724707271887586199136315891770678843857940445665212943980303530997296415682341764860496615164573699695984455120063665231487896379300824314921607960658452766390382001258281915396533129048408173284835008293453281592051300696405654429544289769419340839341763767010863520029783845010666191751882364727569071549373742941606300373288733677095851065258581297461258369964429928619347316440131535115746116365417017255370294937976432738318821560743401658545320776061839016980169662914454184720737915287757495147486885511773103100467835759542878254199160406781738037806699111481874703470227835315017894963387518506643514649356726620388863224723029002347065082814550427651378313916508540722790598262276606116263436678436613640436922298100409971094581513415761280195916856116434212639158240596559046976165340099392448744842915400421405466080993677982345714908817704037942637601443227910719483171582112087185854138503993094497382759223947618780775468665958509146653924888709762454333673414640357323910401341049533015814015850154193046594324777284449339925618547905638551475348424520930306151579166410014720)
            else
              (1205918855517133107427540209478405864334318770765057281161175586289361712646117001824856582840290935943559488939027331637495194205615813535051217412282087194387192070378223275705965973348771934003763404747824200678462385261025157436653033351081496738226110464, 11971221174532760046762138182051439797617390576646448783943714153724419377059677634703099092345772247198807606332258509149761298023955208095842999841788194318585593018280803899981783709820060748145569204713302520352198611873394891663863942813462321772053461462704434149140341106009123321407457535368360139766614076401569913073921872482462951338667189275749621682183371228863719928613943050926468978856233724318137689233245341973080882039582682863470308788294642396052609604298357767830714282468240589173560721114001668561217509819678553019141984143533974186114747971883569325173544306531216348538990169843384268020560360360271078849945743610730458981338058115042265774552355289848344402456316701284835372722669379988026351659049290476075014344181237562320528896980267007482083743073592540597160421921810973575134922654171512368555391673833370325178294198688864947358826050533794927000670209688891741630871168273874021537477536538029520924465454406670643505396335984517622810320840692847661373513946269661151165869012884929651394823593655533797058969721971859334901162030856163436387311590876594217139888244227481106009745524613735049814235905727960276666460822669958474471284173646782062931524969227394047408836279761307434369211039440385572553545573003750200102996157437174680305262371638696851388353060400149687292533981693084731520951963804504985309908502670124027405320135035884410966143039416067718711847341682486017431853929874732363009692223662694891643305386865970945605354768311177049194355293618442294295980076526152715849066647701804544475308779996959518010981565270541614214315908720467743170034263976036887832929024580314181736007379263160579936289236522195870433562624723642640704316594622747485058296549595549359217457908089118816492361216416577925310753097261913281634926022809902863088681600431401905362082156777238086466452554444695423988794695001602960107501367016892280499702551615312232649121582462176196725530330134939844641692134655263649926060669669003754199245641833700685128841935821272921623368579983077190652231900461370460932561519009245721220045479499943030283801742348921952352551525017211598261208238435116378659745746871788517328611056715427729410537050207651792000227905044851661484319841429470856094577201373528788643864041842623801835097919535719090702149621955589960881917631692318549857315174399500481400100819809777412955187559660810138341705839019544910873184740187439107922436743614450558546846812771169740711846584305651435970794013057478280514012070575258470094586511012419317752039758136097349077838729710462335590019161082617920933469071503859786045703447187736283564376347953911021371166437386167059454292751792623030584611442577967302127711425685417865723317236254428727189606641813296030122231571084299979774923855191238504175594594590829016003159185290176258649946659827756382608614119272978543224113428333941212350148998557294687526500602456028503578709027685873996065563026516650727072915399388828756248649537580538067284380860110497972963254874703739456935276486517293456604669234978992103621344565960397229343801231427189290608213942157312792223491071745509681022096675842067041132678635094800550344323851858975254583811092347195718360535869204105345995337343728029232000789202837951360691311246834309116113021983618655429191005220537798785051040763901006381085637884179304617805612223020954318542703130324086621745751465753775701298275349683391705744117183023753872241195444712708829005519827244694877421624684957592552986709475618877100404182391366915413928492112363033100132742847989126415308499686753666404650930937688238616822580297575021898553169534596005535533119635474902280306124281895350967181529142799971244295351653890227223668475612511953776639384931852952483602514678420655667311837521671849157553273169918836558453311335547386835775075692127897565321602689240833397816764153889144179966227564938194201349473061988834859224233499475029207914968133215083126720903501554057574081798042314725292676152943312660713276424347876513468451295208845261113204658343511845067240194944946638660536639350767353735154946079325995351269795775178349579072246255257354729514356353461816994476461455154786419515101846697405564970224500823320777912010232408129402168106200996951582501510895660074514264559412507221895612267712635354577544177327848576432415599632761135458338059459393412487120743322335142817411726952436243121586893926886481766909653540716847271687873107657375836488032857888364179478865037963690794423373743248282569393531491087936438491616583114298673144938017418493687829552644097728679827006005318516297289537941711354403134862678691428174238724921568366730810495824972995191467163723869340474379159510594130957614179633263397577037041454754593599663541997494037572705605098644834274874501300405972545091887043288972436618133335668408420341117810310019444108251378435011228870776071292079203413837750345511286752987880582884428918283047868290247343446901932106606609644251214947245759722083284379407137998133994260220408945269911772645650870036437283381905765612277342788143470063378316058044283168800357146859365365304230147216286828203470037063091892279215929032074955766725674081097712885120026636674267972925482874364226540037484102972003355778753380479000591372277422858902816015955551524566716104881835340376802689576463331252169554022511955643471048182646998655098964500881490903611391410072064259142306328374890447085470846790524864995729795245294793576494383367419885569019889800592362185188582704066238296180821641798826540860080567412524909538589837829895488593030163923963743285337851936537451079948365065386591029222931052904984463590309654221927846083842456172106871378092964794266747292194282076417640842119369538332622039246139560595544812921362831875065705659054212329605360184017398086937844156971648243104346117808500293549443419994984388331356705759554122333315142176628612269434155193785731673605428377101467204619324168441889391267971524143462306025455676342251291987947558393908718283505296519645041431521059144458457458658618665013091457005518638872567509676118356291052696022592962503513856868439138895385758649082439334795126596084694944399116043474956758924359381918088707189811000527326835570704138585501975739028124136458736161582300198709503285568470425362475150217573585713669135427725619320853497082265341700260356311469672641101580555632865098954724209122274014365275313560632761867373142272432252648466294252502849220527445563908526419136337831430166527642253929307360057227519534698279260650118033077867664002205747565941963768590109133485348086288896537517719113330153471638243226135496504223380143318450244351201813256001349630644316848579188695602564139767075282066565229499709679770938471107012965056783406757969763848494025152338288716511704268703538370355678736101853445185492072042784666893421352582675066246142569156199883977837497513107938226992935790101812429894159576240117030403866300331984201372063251995736634063383460057699191224406214236462681682902024777119104265425405255599196802164191207163305538079014879893490160820762417247555092745301885064375836838130518065714557447193904270329846637964778670347599724664359777137546325539965852740826500467775125169916950587311665971999936992820227486790225015243566907297509657673516664727902310420219480409015752484550359043958705060415209842753895390570640719160196171122236677135711262263329776898327287825028720086635391241881002610678286072824939499923424191770092659267969646599602705261784873347200915986438662270796828218548655288519716562723395140357289804157540577898845251402038619836169399952032070621943579846853463034003722758612154642165446782937408203984134627460945610915747511316927313445922978858608333415109031641978083611955702446396354796941582586376771412316989389927721155953074799352834123224717539798106651462041179732953202671325147945988638142368361354908982323329704835882993985458483221291535489642021989304413277384221149004920797144290693991328849951139184800492507759117178835392464606602286919939126745647352433353865564427744947700450253912790533583920119321212478030548327083338078232038853655260144352458880148380494752792018298099954190448686302687244621315047424)
          else
            if y<21 then
              (7438121144614524637146815129047056318123517040247011433824689783484623036165257163030423226436224389996846572968664244129048916474265784735999840118625510070184769911216081214281376806683649577496657850690375382591522319334857855967914141474272877290260191143226860371968, 6395522250884416041924381220464633629632800255329737171422742194470027353074258734088951310047861191394347888771582508166624683943697259789734667751486810550830683874132086881095704430804907789893618357971338669300125040420131222137043384865038102932137231375849413015721926130933729961049324101093510876512968892632484816583870767427872899194065372525348201013836159125098003435160857079046666790263400521522507002073257820846036310180346210469991855236773894582895644656477990094219598531503209735978086937800440602685977263551018635200232552516263748389569075013817940685090876969890676065587043402941215559350856088110059063828001621142841709954302266327142148316842309749932914802642465380253956417184762571904862252893333052333633588577485318903457580882779589137253907044933618149471057058360821117721287306726106012903913417691269789540308681214130755885371336237036141381159639034045394562497390276545279044400393503712380711537128828901978230841451677392251163269127785777708946920609121138594389089808919161414379124745931720538385851605470388331823391697479475464205921217733113774356966420306244062689277820146629082079693154959230764078845172714929855857690755647249802555728617975925490965909198050385406131355299469048922636553834764210760816952014455809329303598302052451880821333604407759683285367570213867939777517167915379427457004929764689297362923549926030302020018799316681734515918122356160177320775840542490835024660528356228893610833899291299597699714598449125267178315700681356188150485785982322329342066917416006944844829945537376983179279696994429227162688136348186933445042324075365619332556732357517008383304845404098523307832614175592845093672573556166745081458134842244518904806822505998389058292892485330307499747088430774960807285080769084525190987813214038539897745056096392976963625804925753136781973737260465529673109314477057850636786603368189888090304350964232569274505774108905125520472111510946702250224225929854610419782098709687488311777087383438474452899280436598416535294604686051511469277830488535985195491572213374862192193499251618186550512112020789305731441215639246595941794493973943285882745461388607977308601103130907326204801912324143771543183107132044276226068105720571758454747028221017973003169943457583117220344259306855028365697483882916064724459006131813384368323183836195742953497217149251821946717492460383212967998515490389274729149347151987026415913077934394609962750802407736901276773731266652233058541235796604139434674545991372113760012692635660499313266783791445413330876050080204969579314305989669558001623242961275583403522376948742968163072642619261140508001225609518731865583922637623421089313855575851710195155794232714343401216272293172572511237221380411248371748677854764834957051084782552174441086008274964898768136046836866902271419521140246696222501946984044802835480461677901443969071421731411836542632007625177111569222583530174960689564154930628734959259578064755518195144507987882762138657867005972702238913943069794783518546968106852750503404277639253598629934888017895083718345146429161445467910118383881949523699023281090131528213513573853337358161375940567704540701092325773332826333128180102940338444889158762265431110880895006301159817680981696641510038164344753398699493255205599959683618341077952128161959753356231047830213753749197254417642025365141417297803866728645719187868283067653510844757931802513783624906939393084201756512092841084557931277798968643926764099745116358978736827306585499031583689686158669886776690086809919147471741769873464718136577966127227870735644156375465191532263926317906409115919283017966727566346350413480902126640061817353185005122061953735552515564330179148329055452602386079488708767723783750805058715345337497356484965846488706435713017198293079493617912589845573597261250042463682018692309320773437336899255141645617709256426880459363495789015698953496408647919292927363477326965451366048717188336551180118346337246772581424560841252362032013416850231051144376555901956755682312312651011506892211978774631620423631346063401334027682055978891269149053599769762103327890732071693882858692537644127597420098293329460506914986195087664270051805508221050700121209822106102903853929860921708386292418300154441224093596329713422784972175560360743652660451274710688589534809513820535894037998306702667189691214688431741140574707078656142584269758298009836861485379222202721572820912114858422879154584558430928458261189885140208279387050165299361072656894565868129457870850737080954264243161334283846065271135745999854331319480023822879707665263940810928123543659849990051569836651696738229495166777936650187835364324962831952282536185555867217434498735815872388696121688548582365761725415645996339747087497993640390837214993090143982127969363087272429145334694672606438110341410302251603938471652564291537467382646206467207402154799349153913380572691161507246344241846975189592817798980648368832661094832948987479676606813090218656953581304612547479538396501913575693900905613265240624406106841225099364508922719404868134684520374220499965044211048846480348026218401075983402904470443306054360551210502613949526033432219309150015988812746932905492583261463593137762257166669721440731928510684550116918633176755042478198462908083000775468274470607837106361791984209247762994288933378423530661222456208567671018785802072675281457793227992214545192566847882739043427736123903791563994273210591996837601989706460353647021013507238986223034025379700200720091261771353010563538152754539653305589220067319863006966287205021923534961523824007614040588634411740536822488960835025625395611117024213677846584996860758453585002399598388826738326172534788460772266020669637947603929119571372645293014304290040845029684905377887173618354854665506739979243511922238126012715051798898098039761519303063288477788290606792446211432153022382428599532685444758571752999196709642632807410238305364091671229445340855642379285702082625301293372450215825850701770773743528500785272079293861743127672260871473004311170513885902638362446345973864160121285616494721707560905744391419569343151238714038165458866095426809792736096701477702436761256670350086150213997142183075245619048577282918206675965698713229406477708497635895599402520036511715491360351722157026951717116828268608191800556694240624988043583661096714539635559787699344508985434516927893901480009476148152258285688537775135119422077206446980953286483283147825015664367589226624564902023079845288783894939418911874098626641569851214419907805702352283966398689990672758383181511542201483076415147900032346132831108915473897339529448477825157830167270828636269808432183733913612283794833469278755847569149650070751433770860553409217277533487614025398458817414670425521741066404359646336093273843703329597063042389856451342878233952881508896611973455843226293976158299128637625279470553954083060140553582095882457401726790901625050021324488979236329960547247359372825630966911942170538637380195685521733636605451072567355657114305323911608530112203826600512625687158364118317783293356761012547061934545842984226012530046559340294035363499496813893785643105768548736290149615633802080792671566145052549190168431388160229763424353874160346103802102044152689574993945296761678395679246311721954644874229938393940944976908681306712027504531358544767597007691792932077163486335988828682857253359646788490255073183180521441876817281790312379770458449713193327825053615370367310241732384355204424027562259795666509799145259189008277296269442917543789651753475136157877013221170917092923114107351882323675224710213400101879604104645276686675696538755857390633485499475023678827939312725750040049924772500551277400858625030808692300751942410220971455829891312126289085410510689420739387114865012451392585534534634951124886058618151902787447105587295251370363613292508775185345405082052455658954732963120078457814285702094776415867881643503942278229306104422428099826662464812690606009907355831665160623202067139438637597032025195210836342576026597876409778919910681568619980754471607141778408342088063630579723823517872668777097128484951104266984811961685734504370404228414758916486073064744980445852705030782846772909296215374096050353654599860515955445142895845410870626623246651191024079674652282099545153329973986691044364038147010744548285519941123178496)
            else
              (102747026984519651317440244799931554277359860202332550793411913511288711560077523778891944945843103184953933726066165856588006352930089465467164396527695235815377470193565306524023346556888406895090101994124282881774386489281905683169088238299611057236644296005912789282512653154385920, 16052353557530464742117294920040081360598992026736997233325278863217450161240928370930632042515045887993786085288934625714952740071761519423992826007229493193434929802268883448515594478600401513244123124573965485695668907388750069536237137425160187986134531375279868598221126701163257274169090835123338326856298904284611833190606437961762261265770201602938952187248034240180967948677195795115357267449501867963880451199782714723205382094519741947458339100037664490755063210023310894008463550716046135929917186951865675974243676457596384241284717578364867442385588080277887521115209166821950544463374093841326418854821885534264189477510957584223167327228302663230204727169895620436539708235821865704233211406745969104781987375766194413318247287778885194530632625347870447644379418879406528003154561733091015657703997496140281188869585354115275898540535321243234952648002859766331189846042284842944530333658660584027819182980569474677182709231201574863833814269892176957215332508046136947766512739634465945241983181389460369204282593504525581629116475877889542161874965039440636114850554794768268911578016673733314674143797935910757623479168606336528879718202328584563524956934279740576891623527008629347179216099661205334326976665261812401831310776457700387071924493817997355962849651949455281377805729989149444616510809580981184659815441683131061734224733298868746846484280046719998648973465261272365969094111359005229389567338572781101899761184914017227675536656948610409632520894098876843682815944225882415712460141947990667600721221400925744248944354087261205897530802490688352649254653841367381031629883660152586487378470712183400564432536931825786097484290697571255912618051570897305808654104122299424977882435269932325354548506448655245558661656608789052931217651511139280690602687115763014256434261819850790213346911540731911712998110302339582171849360846613034478278676800617946408419247490807907916417406839298612640272922074877054827362126913458777856950568556095504264325112184729961277113633123292402965065683653549630811740319962036026219938083588419649536665381366459998182126930460137324718176797725720054215010863203856399462392120012332144206710434245973101458902379207984223541246190996833643831590010499240040161879709634548369810813850720800075322005755477419721428089313649988676423367056784863022905118540676427403777849087336289310040536002754313020792141759452410796000731018138776214220054449246636442148422778084814318883988247397823881470407544972960466760992117488941071049048039235695854827240009693938974980827636572222289915225149661750466219221990866914411823866781435720361677221710351901562873645319377801250087224325697387028729174677964510216347943165872793850565384714903802456915322036144294707338074830807045136273714861154628861284107250573507679339141927760098589795563309725342690795882116613322470066952378209407922059152166538376723526447867485767013667214189743027191620601577631390084263965679446746180473594393313006952878721812009622303736497090605404223078723144212716401687633204447871685411694733239169919650254395755094878033977418275731523360424606659311456398755628151595322730865414556701973855847047595752137062449277187869722178850471480424077558353217083016971285561632489478777350995185485594550865806681252722637558663097078491750293188557447159075867593806809266463013046689215762627067914950907996858387811805635742718390712512815306802123724529486401518837426088309126345261746100575631973614259545437948978567007923118986546951270353580272198775362986237964126447478043746172437914259140465669891685694963677420782025186298845333012290436499830221271839484617477119738393298522805051296026468410377602386415225304208424552224300911909346577533171387758288447072166274379619289402433807348622381901243615945627227188593662012150375653745650244763432351440116137591250206804662712527020584730743381832872434973843402676873767194114262732605792224920099531844303038278596601533541029214418000450290620187146830335324554000459592568559187595702906431819172458653468251458580772245066739604559697205322822494280903146651220361427193119214305885759278221713716347371684681396287645905731568187755818702904079172009324568532485500139662761802811723725204182974973936632690932592433410889747065990836693297397424715363950906517060090931736165472635331527791655109017544697491279278720019851463239895708646075933496708602736845833061755684302815403983356678840860459648416729846119157792511798502777073806702307292118288385145943155601673284134658185066115773284095059337696515783180429360942373833629432935779466190962013719486493104552329846445834169102210688653226225184892048789618544813353678071034804656477644326740520616301917842176498673707880943090465174066487369019548192491773262815160767387258376659356667768122972310271722046281250347342052544773938220408810611158014034781555057054276689554008331265698578980839207369132674772914968927935159550561798440997593298026631664103571143596584392477102285855102436886698922820766816270903862466034202307253679690398887461369023882330480438722418368239035278884809265538506337457333915517202979994697563262647915606166087347390236873949277041303281340631664287587937535859330217556669619149812052823223646782303380041420234612686545184923829964831447637075126522136200602023662135634710926389140049039356704437905713550362041787176785792367395672481673195258701419202707859669073730344497670542402123964921982130519940869263554698189015930905433594026529223200325658123328292620747630723634900197432729036466301182141559510690355396975465758382917094353345052582369657153627392080703369732106767240965206814667131055766166607452864335398069460906408482328551358245595207169854434204103473332948101964154899641194423207241476782239690055978599612196228669090208124171824334364239573192775292232407331886863857591614133751311106561640025012131144886475233891484419352230518981086604428178650273294924612977666652989368420745297720910426915292160729674889871502924077139116492208398909036756956081844620009761837068591798211288050381835700522319695961745740766691143639153840801102786487020874809026974909268161919353728405128909825813948298933952037443146614049597559677014944289997970578401515914179167182722527602324653480752742608229664346547149735069673146070886765256008124209048783918916629115278181545958214818021980330153063042966965617774479063421847575952594321582868348612462637298864960268511764459977057737638725806920913234346575412253236382702557185005785656296325429632445772159326671782711462038015855742730286908070909654668142680905665436150728142011911433167511748820113460407556287331646194074639498918891410556665060940994949462132526346185887384541086692723875023557512046403848410375123374488929986546922393154897681471096257421183490544554268244412054434864764456763350967300211684856103899549996665919126875303618295944281214877973440224517187187024022189883690831931965356665878458861260597270757272040616789509384860446609016608437558680281133844379976628726932977522047900182811469768858209964576627399863508717897699249533344423841595733876182772523338449832732057299544498965394306805034351795366660818358974450398351762798329517859029278890460845521005839645326476847586983520898071829307752230630886261776613301424566053990826285088169962365283209814619501576684649193604081158404592048561762269315816678904369539224501818329721050063588849253191738655215092700070954915871118443355735992713927943087679128028899028225519664779150373717204737988318471313382533370006440362584846388713233228433722415552580316591328143301827133522941206594204242403610883277294970640619612060921243813971807032388506651935813989173258634426247692271756461585436192327782913456130579437304963810936706962543318863763767442393947024341164965957161564877158317789491843091941468868780274475941996855102153342956871792105633536513478133929023557992092872777156150323306762247185918968640112959993121492717860290492744185010990315020116640214203761978406672633678593839632432945622200012787735926197226287399039621047447404332001846822540032997491905832110473120688882496460181006288848976405774686015472726120167350551366712350370858440094307721299851202618825558897816412176223563420268180996865011599975105974226706945927557440480959082935376577487262660009924934159396041651041373239726047232)
        else
          if y<24 then
            if y<23 then
              (985482031435859904655744724868682818488766797201676370078874076800487739609352607914743714493241806527828310176086807375048879278617611349995562307905587006215931647748984585263533493027098909118804613619593632190023675438672313776717588916048823711644036605007740405312136875790921280115425280000, 5364031741154018014379943057293399302981765696812417617788652770852229177803017542881607475292489728795889778924818834653607854457829234094406608707640898196061218069076015485304608155745479165122002029028256707335789236318351442203506279067095059171642427489093020961885978910459178291245349498532999908997294381126842693265709622327022631184927513754675462809394332797869091138839146903682781539419578162008364916324914848701312017125760165708710562637655091284142180496653992763324375445877627226633893655721750275747328401465685600650999693287175038748599580430550124053254072596633137591125318476707429023835759763215687274258122493968932761916028162798848575249675020235201137181220777141427651661305358890541912358991941627943607956664217256039324975724220754875662770516675605167044084536727641678341796695509499607224565043605301509480419135857419462506662608180686838003560516422566053804226184438936252667287618126047922364766804391337280241382595150647704384352168785442314076203487009629958780113048677032299582196959079796355034654201355885945344284726892287494020657587413662365006144586647970787348355376912301279523498325037199103749970230333315225482977578238587268059387359954204505948538476691061400253432679730980538714813171152382568876629088456664648084880402742358575690674966833741401051758955957530764879539137219536995649361448765737003622142990509611913051401774021902417283647373137660726431889710626499409799680459001809171594328060929598509417024154359372442707701859177884545339993667559744878949200650847336247741834208905390089504518916283445615194102672650778825812802874083839308673100128479312519286763735135990400336840840382483672397531103763233883352686599698024454725839373757895953671015940086073418848343172130648257797786282594374371280853959258410808965981998414026502411350246344735112350720296965904665108748846722222285812084980942123268335569552194395433997406284877928576310829937599630399961387477618503998837634798690463796197700999992872629594116584073783500524785817888884150376982021546549240906348537779823604662596490654344021593221380667748342168175995110624665859318459763089347141543641261868322597582846122822760155182710315752467454052082927258469051659245128567771188552707895893985127431772409925493984871582733956786824841665143491787909554218332635183696855339247489864196140592602819524676459291758770572269070228913300688328931939393802259519451746101285076602784230048923743825238911114059686095857146611093987908234865071389574918215381845419876874087455490372586029915353785243746169918263471411005088711304594469203367833964565512259252357613748464874898767745670734443213943500325029823247063852516325835517393719383767552584176983100330811339688385539525365705481622019270419886014173038700427355821327552300490193368169699636183396854473124398783841473053506773804864290294698325864654514052114959524206847469685370192487340849599598195558461829068559823993428187276559194626928234063686644537791421704604724500213931617684332502005323656899667449476225421789324286371212357571780299606436884415249479498319965204179491587427452465797718487754238628192919797381736587099221008148618529606312675292692587620830400057914356286095595326434989147984290152708186309669810853256773976938353799928600725959393228638080086909535266363215309844775185583171438892955764938982757321044889613729444460588448821746602687222307203315127524469314169223796932902007381242995003116046598510370436946895131394767452293449059817711577732942287691065942825918235165957660630090787246362219078567512030047296071907098623598000158371349354148347331891890911926892219574090142716346143552531939677293532490098309595722785205570450225896498574478488117580429951024760838956779915876538672237779942954745714877408381990841143402669610276899086647698788593967338976393438974922994936445482125890200562168089567606751147136856782359002974517593450201778127201553465351510931887495880466808651549574623271606779265641512030981823795391780070191570839478706940875573781522945705372417602990191899020968026131181312259450155543539405192483714171474884150375156726077537645653345701637519468494934109300279849876109122674317374426045768974452530496471180498199516794035728512542572408904862336366031405859504881787373077714917444181231979199138637743512570051194816312697770239799479707932382706658548892101482930520667141687507120251473128593273634350960776271910858062356342137004108775512604573022526269864584295216967569926645504983864842671653395821242696563227993771087329322356344687543267659068502041961469460776260267027387756079143314353782286254212177445907592847269117581571604034717821923878878271813350976793138991598501602874916460576602873638327564910179722409421299050425754791114763487415031820193139440337076487449971710541482128948475972712939378660473044681488241402806081649768619516090854542606463877803673208544203370104748151889632750092139122567291822251594668246090454971270822488366034498916866400399613363047647696722716898789055379376753296533565903806440527369080385030873143239514124875856757691688710290371003580492122730061099628677321517015106588603451552564527943693751254490623734911460825285744753632881719920044360937698123212945867575344291477373305263930920512511545402709046666842847845845528930001598451662715892784408343082582600291629105790867038980370215629923632774344231516452444024430508506690347654730606909809363191702835657748753573905639536848110907989113493506952013305605637878448599896959318428758215489797028763598485573422393864525887245510857847554972010483751356464748987629387637060057653542793802695664640863297299007543021595258762008537075660749973041130403991805417039962271287044996774478902287867931769219035648327098824216026181750461535219310823222578791378886417692625767250581085851327502001065313751669276008004150465656012171461597355389849885509686554095813102277923077556869387863533036661473778213529186863702328458455316660749489336244519523894081060339863567055677616545973492460319825247454769762763874492089513227155100293431774988022940327865726392691772678344060540554601547837075849134133339981543898518611733987753377998602017123165942147435856759414938859447718082582978863831556165112426885436743638167153465886495777623214436227336074555757820475336659033490566202623380960164671499953331052623447344443445596859326453144024107014536630977382257459358976798516743602052587081482510225306161401404416598176350877779941922049271995339727259063562744706555853827629904836313459032148174231197382345183984115142051376831719775264931360567592812254298227286603174393137833488245971280814694284292491426392117970176486128576842201961825638425816139212820046571693544928363776282409115138650222593913101729188251164318302290482944435795964359740347920748445765281062762480777855856523523266783579862595310372486372115556909483275184783844888716507799870780405566661101876697669022254718335112621175758701597413725338659217275115304444134718420683424889088187276614364046235491799124652805216607201959099848775427340573166721466983165063421534207849961081518633335806501736119121654882012125577760469360255802597834542914305699631122502709855548822082761325090545212197914272839042444224732319583276513613864819004938215102573281736624601951725593915112859804888392528191417049605531791863077888943870046042937153219775642560345734460258737796417390120819154323417224011127668228351992465587398414700400113229981739937301018548285530663649848517429319490955203549528110184844729277629382136613854585421008031287808074388113251793429061693821984937347651473199454512487242546266110380144433152531011278936378933665007357746831438557132775174960552924887981385369025276907429893155859050917971545469917107997896566556068294553333125255521175480769770626355569963788653777697167706677695669101955805263523789016279359097152557217089480172651108567375535889098195063618304118562183705999732449191969413229899595487607586455955395773894058444223967972503706584585801403595977172567340810623747489731667585884248210755196556961149625983552653807110615464193141739413049065978542717375282121800346305832563415056718603839687625439751158042235230746502210499256951078492947662542353498170831703135938513440304618217395212653353714463651614729237174629105672135619829441356691184549888)
            else
              (6511510286411498171194336638287013689486982773651505250332703870701609213267115027287720322641177250706284959580948065566939553598367813899893501155172685833755357885955306929079490718377095825373597585697071554896352088781350449778689967290358421946578854052861869297888284232327998120858075073375180205195264, 409634431218430213344612758647386527519485059459835821963153458415694826118202504905397128406158169587120909020738948995826624108014629851929636672305192454582051513347121252151004135442934268054414127872828345338669395232578562242850902770051184803007433491479561479737729106639974668273205345055134429111060774928843602753754136581229816111017308138878912485771343915571990728609561012226511731986356223472826816381938794086645778676185346651487217089913120891419197272097020524575305264234157683130847845343054344196641610912575344496701618770923326284034896878827723347447351710865823147403377089170536511249390318565724873911152678898703928356354636608060480893162259344923325794120072166133386056771054813730776735912958165882404399713291002154169425504652623603855294756846569976146445069337281083174550950057614278824779576133149226600406667569313416093244856143597902890173974473502160872303539803353891093982877720271610407791439582469286221473303288233002697033029540258652329317033236541063975632690346169479486656607666205659588603551033613782490089282552874043953531201585579491796567411839235321200889899750977521148034842745999431596457760212549990309893135117426271398532528088950142912789638800822722284991727541414802822461426430325559492396178819641535505621903622016968470155801502267622359578512775796737504011895123149463738297588378543813845882765349215466163446092089805305532081584224998305360408310949576911871040498324510241967501683038898035564034099636052878294050625745027989102786327506320845733488372912673549287843395690112304146934123102366214587657834365972495982793602079586765973682030569676738715245062659038926548188173251364471963080461820767039646128391640444214760541638057002366187984949218619776529210221558458533387926332946315136482671431471267742503551325512389082729806692602584277396963607340473479936685578097852705369277416594642342686274569404143864987714691623149449600629739046416604186724711334133105172886065234947131184105205113166075927960119370130783764814404406607010505171823329288846771975155553135061922367424512947470352578650621970428039203405044194601971602279998556305015632359437568751615394529433480062608048908119364866567418425866146767836188625851018931369081848665141778368966992525733020737811143551549156690360325082118583941246796257134922560781870543873044055444713191493582192232973714162497252759758721872853373101065753871268292623487139587459909412231772144349134266560750578576183992589855218356499193143196053272111282606197712771463686565415218880652056132390802143786551773595362309508431818350704584054260708296743134134692501013577524090206372838220313906929461408101877305432915850440452790307563667292132932918501061654346441827808318267259114261923214819151317996980186162176893021211389464173112922727214544496082473285828751868097317606994686046060671412996438145768063773517913945841005165094587886950871558647040158300909124697385552538649397651375618335323118692858560285798528938032284888487653854684431451758752580518339820653477868542973212366828663787175775966946104909325047148438391972727180531333879864648125701708593065061286311498843914499458773656866918180173847205347841058428610120667175714844694880242226610826918281407666939537461330972316865021716841394866743551946280142833752995381645055350269869702611256492555420142544046043515873744751835246110559979128557423245483016899369047455243131653085034667835483540270799654451111050833321108688679427620791910872165080869115861449317349303520917066077183651815698069293396694753981123447150231424052755248387448317604729245323648730557023205240062021946465508405415723587828914615129284964986119172725315135680471161961711651612659334717701508271647425647583809350934455606318324576646056744881988226610416963847126827603604961579977534373082042187664068382915794159357175868701751325859754675861954095835941274431035273177060363328647860005161771740305276062068351983540613907750945344004725911526339126741729664965966594725985196078067573245129904410578492340449502493951058852110719755550570697979841328942168269467236198518732708421396055698428219089501441217019819758033416025954248189990521879148146204121356164290331192828603478096791407466407668483942836427279508292168745242909028559495578510525077599249038001653828595093922693794736463696825355830052171434212350673982447350515414048803914974797160305625767683319921319049902676736522058610817868481494609488754468048466956607902480316657614364943440516202541584396481566624144233563977557847942740243929747067660950547204819702392321499409823225673378341664071203057690209081299956256745748306772387884017373221322564593832550922692048679568471261627905960764332869191803507424086666149343848274762308551578227578956438365848531107395566020330631318745527689122923138248676279132095410976169540010143123935900440406950157794964234580091199049341144858616918748368987402100980809659722772868170017023014272763013283502971702212293932240434167096691278621388623468458829581404719401295797927167833261145620384330837701035101916832092332100159294864569420723727168886019629365270995059884944824060860287863407221473262357648203874919347040435233779904987199626584033637399103059412112218640170857498758438976030894019488732215848018055681614576097206155835107630393253107691326506840383678711696541050493003408762198116256834190312069792127331082174665189299319079695262417890209521624045708057514844610845241821547899861324193029431957137297552466501924906282567549428822757044825439550877214868780267278820669175262213258663055331082150952007672226487569926009409669511426021257903209585584714097778486480153761144707570148997781640960718783713988518800813712404173039340905919624250844731780479390959900576534760408638911386773462883090225910075260240222608956072077495270509206459012001576132605187195928168586730644579312706600903306071690831576825179674480748683608945909280029587815663448906851490238579401728685350660781731377328812912796115266345663051336256914395431623385300012051258342037160967529376835828338651828546933753724868524407574557948760988568192500392301264292756103902858234880704232089661139734566654739514069415798586898965142876554732717226927571689880968790353965833227700751926333498027796607691230530569820331270977935059735924400894583914469339181548373094862982358489741454185380854944410502330093313083986975611682830014999443014847645826250948808503401320243647392934219389925675860301158910142136162941435083443650569812884852063553043993237756695132290407586360394365650027220694823688744996524256110413119980931193088856820108052437859200918359532283671093421368252936260548206589888785808589567309753593266363242015493699459024862695268502893765515407824591314340141397192735920316966274438743572553872231549897929445009842753011672050788980038663504686319221682392170422954441767480680080057264793178835252155854606181310680109887018224861235185744743412561574345502063029222890786847129203160306584376398951093162244715345822492824140285886609498711392213787966748700433915813670287959446024612134020326227833147738348334042333162459768318141021614004580153245170124171172385960577771520342527255463608202863430276198835346476170468217750715300221148544870086894907826207085994386264773516018822737317932741451808068915672736693457160760183170922039801194831412813104440902063055232375851537907678843464423561185216384820461872776805705936672076150255586095189459005617369415133998110196330696001850198951353302152415803876698355670464059707749727143612071695001940736532108572042982298172317440207378186259020878321746471223973796421511161089079560308542787051326200895230249051820479507167580802839899365385260954635086313519003131743810337263070169232976189947514379858267819670809595445027734490905144952997285500034603869765924755805820081473442414787614833133975830621524579247938567370602829205476610375068898894494347417266771623307614176725436521004688012101756225901467718086879009775445195580089568786262618962517352600256741276594696955206111371349563316018574716831154766824775477267142550505725871183465038171383994864615186623934250453425274583213784311382878769941782794547741273340386473604245952902967756205801796726623614548355007445894714884858803013706218702785471733071503056233770444892653121041105308199482516282539236648991517071145989891456994388468245526102689282312350168934223370463216911566537575813802360832)
          else
            if y<25 then
              (82671860590089603215922530123003428833835061057917799736737047312132478016033820877730434757718249551171206402026425189781903114825705362427455723564415645866741958860737562752768101946329303885088261082497480217472337710911218630947285347520964704756750222090567238343382940600822866165274942254659761599966467773098491904, 60707064881218379026326583149714385961434649453815616775710983461928473220842760142963642901082411287303036118915699929729471235986030317489983746273623076928845003489848993594374336022885677847908376048150430519493556340103659199656309751514659342717652795912698655744098251054199760797705041329890297218839651777304108941362794912085225329347865262091606545567165124325360964279715378039252803400222626316114737294248982449469460927286220595386208512844712063422552676413680963850461158455549935296037250704476816412343615668316933096756727835639322322965993599179515761116974715842293710787282307524484710144962697736934259300101470268027886900187572897040076712835779996591963017461688927291685896755566699382130228589094408897580303077387405856534814569970796632378106166292693615894280256389726137996113347956143813964594825540806572521460508504896787561123259444352946420611061304368269756539375353501488435847312607201300318907664874287845958741010244507004652176923929878469337751569636163153185670720524488953889353907638470798646445862586605906247056391629214705087020580837060063704781594992549052658627949266207626392297966101338438495379849732103721517161040795225106269096643902464521434784515594611725961603283484679660339380995577213641789728151423284556160634701273192930093543321138279151920614679499079484272647663291656075122984164946213074092500854597502611657498557422388079301125651167148960349447514068663676983545083390588110819132733285143995637009988696661915124145898858601784502263738431457022112240004397054305162918331298564851110282612342620493447809674929748518425680882587119465803940977889740008275873362954302539490635775263742018490844769449047764567382947014501046173273398184197649792498823667389373557703515637743535905409746458886848541344183513587725483204548147182507504650818550132618256027652265965196774489403198190006819564204159877629426148430551306199870946625489000123596065333095086369925001750298475496725334925920248776500689092427821817496053833736623617201671170061429027498776385353688100338509370132922861755544331107616221384017314882025275177483615665935328135050174234328643925380687294952995085945563439452965876958062776600549484893865188783559355471061812765418451814625022096395604374587478398467445005739355846763925972598256744670346846280670617876932206591177028614999939473759740735121117792236318349449265054359413806830254167734878264202723238488745508495400038723367859961532914186858876575832842433702925448414908506660733707441014040662747414109275950695262151127034745803653600135493407585921577827446774294857458685145023347120726354496636660626259584551065628174140197454119929821672731395225043357214104270330291944217005287742262261773736370436272127170410265671513639169807383816452436457089327938215989663590314436812461940110999521529301523792465610239395138896533140689102232744646061325168491666496844880663201967126983157994216601206815002061843959001834598615784453833627104437606928878162747648728453567195660862001113846321734868216540330727653851086264071511444632960516140672055700122104445837539734667272217603558723595059404901984179091101489316507868763132354274073421698994398432425488516050468521518733499930824496905394828574926859474589784154736580963885489855110786404682034564453331125019164178899088870513327656497891579355189062060182327226792375104482198537295310151274941646935349397514456338335872651299626551727118935992202227702001823285484268306497295308581026871847230224916031910417244008568345222642453300356878934976370929468609603611184697776893212428376464990240922161924346840382117524813343969854098116611011994491718246250708532546350571683793283631799884403170356973491825268697300957459111018207255996376393747353772677535764046259323948394484449695376220570705615491097668383051556546927047093783085433869059245725425502150796584855869995293796658778103666167021858635063595153594418241944895278303693831884909065711956894859234152105232654709317415100165375063879894062699098715819464581472437717185901605890820119088133935251722490632680277396330997736744976285132382411622552835106711634992130067684849142436945274681253362730934515914368036239081077462718540782478435351150978566876316612112924000206526096896721323795589523376724667650079933867997043815230536020957379661989011907010945099781365100679823289384735155247539847073285488952227016420833416702688191334376467496551954673581367929859262105633135800230410433768780489968702781724261562487014111032225442208688472531228959535533015083052875104375061390411621200155257439642875767679714246702298198706246396165985857191346912121438315835499125043946058455660714598412999926354791424771370016297922855548950839909817113567640341019607709375550732492838053479973525399041928681683684173149492138780696329515689394828898415265479656697249871334914468509687712706455273736614373486368529739609662840955902309744371642489410607409769718225878533973068107484236716040616157160498746447178830398422627103050437637362985956757885802389964476255770910561274064341000169155684869494099164503546537357305209676713788083849725732801573876629957924584413508171815244378246276741047126142114713409595128376679506008761550585504753849965375714036956482402065496605496838839187367436267917255322082306895328964780292359478882019394117697863612875309444310648074303275190098249808033148754618626400329773358926031529758012149623703954893201273744616047566377857680838997205850927952030999476315953477211844488892956534789664584521702453100456193689151576976148366663348222621117927218835440473751486349018577051038345699129858970899687550952025832235341393151590010339948136849548825971473307111438301710732456151659700982593875847624269049101889768238790155141533154109161667042670641284969763210627988373249764301319685423341899590450431792671430406727562990445341302141205854898498473587003661515793988922985846455822010595000997836537847723452689482949968956830321101690599669786602740810592557031195846330345915647570880717366249603836161553190006128621392976831029184294819877526238702221587032850352161051636897743027927424898208992146130403581891212780088505512071831015796354321932479126518195532647289055534157096513242074838310977056853409799523007878146459455696850093333646392267355694217651607675304487067916310520081171598863338989750647132726924728059996068056631261573508768333401495367785632867447592123354306578463608401593966171077391393248413189888007935734112519448479836632962534438284415173693499902241772670963777370355705902720921518205995241146116013069397938450516890992364464366696857927907658273319893052736149370462707620600421025430179616730818810905819430061114209067861369786759032645447225050909249976876294082765927514108367632639162003636010020466398977364099994520721743098674175428843708558198622108287578614770150287879874504147168682024671533852964519034602329511425119285708559333332921575217212494058289954895650027916054921299344775256107147343820173863048579505632122187481548266736016112363554750417440350211430525869406918136712654204034754281194118160834134143992424137088266604825211497357291759716806175776454980194898571653760317340207646948174522340818971203711286845889924977357642617364525900671285729054686808867932350172821689460519999558259862506279828090120267714801766936081062875168508272177966899065030605649511176602690039271370319002032808473240775811559562954944419614044877824137304339755937533708324043684033599875822741687741637990733107188365996140216945859886824779101533912817527606897750197361282547417686684083530132770559647194492520013460437645660406822531739809481412895123499311699010224962370242255506719997101494650793275335558144389658141807604793894022823860016312051498513108389759854805261397947103142363689590461346235205647117655784644789522413374148421042145730164679061783621313047110363914276446735965484835641283842141852732208095229582207546861907788837669733296502290801200630631871577276316420122432311732901119095389066483120667894677990181439600805407404460119025698451410306759551497232838216463128976552251812296745631893666138028170424557293177739991006867532419352011877272310986353962626153140150286791149670488972735592747271399165376235339034329140279759925186139830773077253753112874316775450571876570497024)
            else
              if y<26 then
                (727216489332456240312097109864723864952183858004728258614203404232034350330947990812856498576241444189589561535178541401460601197005600627059505417461787315031639015370181061196676364993715799307354253271973820684119866052774627789304674872579030993443255264963865335071247371076411261647122780621685010250014186680083938392180950695936, 133652272893118606169812740864289944499572488106218731401726406010473297708318553649444862395995180130459165658541210887239755528660504450670167513975164815005912406822474856096432006168307316525989414231356544289088735841678247301621253457158708198141965357844411976934325845734152166777868601115489327364185751161996005375702560260504454236527602726856261933402060945659832234165426993374529654945923153848448623251954005522346166952318163533628917471409314073204717374398448439871638755887123389953135154558913618346019634445542426689654000279869740562845391093194807499216612991696559639573460556491139784084712041554830759857419331080314931277565153694989122136544543675792882572930236890300916947987881268584800566379018191933478332627012107231175873581490521445928747534187260408008296161868784063669350176682534256247256695322222006902127757916455719766264903143669014332646602230860219237694820700698572503907750343122716688610147951801862965913730844203757122760163441157533122527201852429331750800868291501866584567516396425202312486425953549110139631074419408421178924948757508704691075025161989216764836325731599430327987854942383772202887596962232346674789901014447788967241842746039627704330472235131982880956740595890589848361445877614097211440814914633793827723700386246367822904851758635303034927866080765686554600123096144102171481217597385651621716891141807692561935766245564835394575317745942741825560097339408682287947812185803683999768097186386752828532535996266555255189427236163867099334463399489023310645718114272099466988028665451502390906039666724089670100608515558867345677166405131205068241177988372335024400473098325081277338614372472250455095181821936161856627623198874979096647410251274166778090865503143710160218423022724056041301868038194907964581609291750580278540607043876442304100844285968036914504294838116598171565547774730841135976816759347296242888741191562196947866410884410276256850430556495646235337104607162627836239365139364295370157846301840185857781900490291751931025532961624173537986432950533427662530561932938142428518770266440555463592647093341479218123396703024977284588501164848090895459057831298092006218481456305511388171702132622674005833877985279030159637757194170266041083801757555976908544549601403540191157682503714603576360115493786776832435675881503080922758218618684471152885852298546519138920121165791617125373710196118547583611176103984983798812903490298490446956649739907258595192714361007216658147273355365577714232858476062278070333306728785806414946551499486330593564338512389965735332276240766032966145237046369592245934178119692879384039624922901564588853546469869080390140450134723392119025642717641072889531739191827654799972967151161903702491625433078904708441166159268072798000721714267900157235439437119285039564236773237850417652809530961358664720344790758624432651222252246788206487960785926533911149138733974087131145279317342946046311135513004204065646226422797227174560230198509700653024671539486587192287703019197527369374496703017838872568756739125591888154068482579281572473789846007265376663097886357361229294149616167908545675455631337262475287667169425965462118269768087860286034711477707051787887895830222476178428655763339370518107006545000382389412095174317262152677948573523147938753972450873634335824213552285171975886965225111334527607034937051852881679596895812411725414562482755173946170363188573177869955938360793385365618435766612652818331375963805237798820280187435984012104980112298788041674716816354669878378620085792045362691036803600930120116742229087113289821466140893430254916246048562064244271166274061869958654965095073260379587107039020494333419921728008249241809166570889022845116101058175710073423993099221989084280693928363997268283610509537207068486841250683289005754904815465803837453701636464304061301446317962522438567893556306185119167916182330591515389125750757071202201580063453694510865675751330196551709452681149164807221664826025177389012102909939353398926702928580635855905575203388757949669755473894181189395673440928832803230429435532378786249600808083366569784411862071477725417075396878706753867741846953032828193126860502732853522738888800495100160707933966552699630512756726357583350816575917630581566527856128618149665378720906405592374128977777818110664609529008507026328189480628618832716509568875377657349732203796884731404730449937401146011821330548947574843929823711477138405307822210520156897593094564519573729061404986328728265092339741899326619256412247985298854834200758572010131686229953101195967791733649713202285309439302146033938997175950986766333922927599713324354682247716185805236128581947794821056142984619153462766894041643722617253147741138520823456000597546761752719803241266239014866825741679713159207751146003584029903749758069408027504973853863506791113164045573088522739234624058031624923764839024548841639507568317591284649632375377840409008909660811112106182245733489332779254991956103568142766594312804769279896343955814125566689603790831816461860947784191058132953188135138063565767388137652098016812747572353867691894886657868497041107924222820505578261239067727908883713605715950220811769400058639654617100888626643965497327018012061243218425175203003927619330975939667843428933832386212213866909395671475777231621272867737292220163986853875693360878735788574030910452483993169685102877326909013746156592701123695078713720236764648162481929640816261462912418059885517952330708378430347727292714366481875066891052369330912176873078721856526835424093589239026590878341821289923660927803207330800924181749609968726631660587865535449456802073418613681708661319757365911411185120275822582012435972660282719649926768770534854571692765023576152471612825562486286822589011468650752753902337286579739215580268528190485569335439243955005165762786160531184260085092790515902343393510486934744968797045410058319492904502313486739759037672681252424243326290135670781162101150199165985903523524456618262137597782226994110936326314584289289587122438464380039734656714577984246585825546179493326772119111981930086789941773160390374267553592581963467133427149878320406732509639474696867389843824169110357653834001352202556058027455646551627900917292701704662558988724624366543349900705169334779337238307989157948045021942919119748045689451710692597162837078866896981819713688572915388189947634384339859327415911366061032338332340797851498523862594708790197946584102870449495642803948906966944728954115982593834457955840521122637990744052386283249379724723277593128255037565149078095786997170219463305757118283783009669345185638253671808089549446474933770553009736514174143941749462758090153819594885795710351315863472271392539578378607025820506112461116361142391382303648265186399495422371813001773004313923347304240883034999593126185620735714879889676345405414361093111684396000861876593219712971163149254080103034078804389966956985131283986183669210260883876410950769277711243891404846000393777329090493991924709208126324424382985948931816652932685895640161675717690209332291327409446893926653746683356506432793469460724194196830130369476531640679185935006059985783162867837155859615262194915490904934069509892560097650449738905487490174540644308081382339112311600707841755873201171578797906093283200010271277952288586834419223173818671632835896470557978304020631149025996680147145638284593124412023107823133443359596946552023474730965516889239636732609770284935256286103973556209311160487174397602675664151666127298255761274930709495255434544057122817985983671261590097332813868681410605543243959384681625981342441260500489514625693491823244864557674759317282852379772072238570607389475263819729804386481048783576884985511890193977237844422823015547859882978601924934269677726505433345922088391341525836480105857607374060435736167991457199562278611934390703425770428381279385215319001653772145795108554793661049300888878654300732439242878718930601213718460534901642229165067618103846349665074782510581981048624221157983812126475055066629662898881830926130563617256005861448015449032678980170880534014286346430575566697352185528803149425590884505429047921901274577767237623751246847840231974125830584093050317307475736355687152280911058480348169677465349633172238275866070048707906167883707420951021918518517380439253922529682110144145177865220110040283239868392904026598514772769336525067792924375483819751565921264644279222130236025510777733396791497726287014729982826946223746494398649686423915689695216858058732284001594905647743220294646703688912757259319800999327618234843136)
              else
                (5914930872701252264956266349252700297509568834883523184196233431042183339588607417026813012201521211153608878826362417531314275385787908965551054737295195187141311274359904277736100322798996925605006352433211001284899269135619625677727339184742908695506911243466203830884689865386499044281689173070620062467631637071910863220706778662048969229467648, 50341242863968634681736289981656954161228448306995583415748653858269975722647876185560688733778819571541992016103816453741236038537058323418990977980729504579598236451322991199105091377391251346883544479864963280572706514608436701882790237835516443581101342715358648576891993719047119462768904686139988209010148440261413588917901278469258968172400759946582258217327637057069004617842136127417467223615776173630634769513171351736687829772166896677458033903217499127539841261863056683536562669629741553707163078262056713810734674704356966249975681544659292124339968248495459986966270130969695547296877987028023618632420347557715856966573356959189659169204527977566470433976453723921003939789510026884741683966646926645949261263086224249616182265270128567250042450940283551587443213769678190278837157275589792230901013211280830518735203421883138199820623077150779490130447738862521483614801064207807875736012988347235759966857778815678819337259662872385747896908409288650068136190656169020081361263821570972209129720421391555463907179498205679879275050797916721769543427253338171540965418141009162633269435757843749746809658930345541832994776029223779316518180900965820260530856490585300269560236504587190580511593341850663989174394365849730291975979691094921292981242233122071146485372694461074045146686490557248340436421992126939682250045185252966623389342065464541385524236019113837777887194224598873082146062573803416217136580881959867628567422801159595549021103906476306323452904964063491813559806412667050922936627730128233083107540186787112747174351944064747140178039404537565146618899280001548336593272957953770639398904875585191879843403029224152181995115123246605486571197454849356750779588121671593039752077169850980539879912611532662133235730197487200773677517233442742917014547544597427401965039265412006997551928485700344413933471655745649168299357055293004194372052051684824111944302857549696717858548045655205014738222244535881245091413348096040553547929496955937362399746985738953141485578505011415933729862643813604866520176445567422193184783636917273351582933425296600744515872190649826293536397550631289465309392417260364132176355867232142636705472601182612572338615815541738382454735057227548513055865860486328705038732043667497166208044593351933678462369133204741810959424762945100474946169614844640904063940193139377125593147693727161201039861469335292557492351271098477356527854324954602039582196761509811686757701446423977537690449457399297875694053502789369582926847818588664198341144526225030266030338677721230453764440853241353275542298373523392390318581494235940377735316752888284846114200517533233641584063411452125781166272479903113492157423269111039016816074290572757706386779766478107458475003173733933533085536788320231721861809370496002137239909436170190997302367285662635076921339081147559620580955903480964080765225753267889432898510405738382323524598541984978942742780062776057211579384200364878369479190405247361325416123257429419502854319494072861450338763942432556671033251267282481319382688147427205019305722712975912213090468974260850336899819653246738303301937600436881210423279613511333527838991920733057607334123656521490880200401871230583660135414623406473264528285410263216500074719832970375925746769788627005921528811571622323693266052198559659105709665802647024822066922027254687323343482726625138558832933453154519972703053945495175088278701078585592890164444641443645747167600314989918096242964220483539464097813582661267821917627362701844841260510477418298562729364655218638176830444702090538747661209632382665604244912689260588384181720869985542317981970167504382089409238607133346734025618824585727087809317683104092937054672111984929882932821936838872004823652158773595986551387625254763572737413317576371034842034902988284233990018851960197389436164614450843155688801196103798748810185515870679883302430277003962508863082254744670108070305091361917456298228807448201693198653493228449743710691364615634842946490034145150875047355589981933263248398745320945653218987119609439687003767557175363895268744226747930102701514290629351177045808157025245494314807069058539695045088249216241301846596532182699428585828300317035363430117099070893477519054208184548805179420664161142694981524624869224501012797400051364784456084526179692694999594913687552085295516121046982578582040642500212729266006681223107725714637372627103265657334133861504805152402349196049669673923533190194226395853796463112820916732060361832375854690561463567561770481749492475290022679753939170421233779557784015800921996106910458438669007000219662356361115728156218847589713245445833162698720150021734494281004143155070145768731799868137517994526056973267155764809139938156161892948303305380007747589412063032759780999109089229621930758803588029155737443109517592666794948269033923621712316667680438971744616401723087377294416187844831989486963024929026779132780439963618667183171229176715267583303858713438652481272014880098880335633843626738882386248608835579164507282624420886599006162687290529179686408854058089168405680715816787617288018242139363041116867172574608771118764335480661278403863504978338484547898918420924239761237920194580382339713256404381574058075979171170338690577051479185481794548338942225176641396922396035444030087698334179818129112403401382021412346541057961090135278556880454245443586606300438377045006301345891911734067510016216112744017656866729953424269520378064631168420117011398842362379453807047773006438778927663304854267039181991544893556823728191956997548527576801583887637330953444510814857448744026216268378558756389918140797003793909920020755882889739053599395799568951037615396243896889855790264835943136104681473927180946600596153322922038364818433431864318024364367802017018028483799782409003531477142785017692584144003649192054612225616164055842912505215776369219817574832808778903118980618339398888791900859887983467014908296459383860178936034738066250360650649725900635312890384719083216718277713302268815790338861139780916197680027961978869497094106307194875922443720340659271911373444352040572070634446073176480863558109124256093747376754886336237750230659163175298209749964209880164457102981401954110689983655541428323427486471920623428894388448346822141769096113600541693668198577540105157626621654847853738296088074697435523836629423371315639552358752077937554878342458201832479618791716023358962860182612238261303322955313693225871037200910020648582916369700966796788622652195545163629701739927139438726986615923489153928465644622891633014565821631205079020773452610451608112157105744664765764289544647769536109642065081381696965769044817348326026443337409113926648046137902515866244685774058016129451301238203612390536183614024286478036556754839935121741029095445776233264036750487013601528606949707882333317644946864279863797858507055150284500267705521480321726569310263215495596939644923817758898159531999727402923571780088839754503009419606814492622607388139771321681194903287068397125982553907931882603197315589192225064468281474395526734384640217289396735301351009257563903784613345592966196890017561895154970410371579440595973027469733324310153781690052396254820871514714311351051357901722313909768828018647944527603727063890356488551712292254300512305570743584412789236517554864191236610023505345723430303972670931335340254073117350033002896525022894056244035302951117052780584045987507595246976891328392349520821377978053419490967971805136483640824728031043587320772498277023568766266216073830717753694903893983928897668034186326205011465433979290154292451153674267972039859939180174338850564453170746723064296219068874826724066941690945997491131090187168877316455302375425820476677026537125045040380286902255155679324097602941492415137194234046481084190631653568047850368218945726773566866234031383441851051428141832178552674548647308608739096646804109056326225494117175412428305796231529832001083261728783806263525554771111028308610286477956529248084784125430865581534743047996151263985230326855586258883166397475737845205122366906965263775054696340698088408355975889193264629660390376418742180744234275547206901687087988969720836226940221569731761874033110817589960784285555318754692402265966540889872941237604166215102111584100575367110783881376106557370362377852009277726265928715724600293749745091378614486716351134904090624)
      else
        if y<31 then
          if y<29 then
            if y<28 then
              (69242545592565150005680254390928861021296517832648679636831171978667008673882833504375747099968580607308652816966600105533649468559959226809534775057570879797959113561176853517880717507681307433406037510068467267437907429116038144818258014543744155999163356801195197000189822080338975520126799486692691019195487597471473956814193485738483459320878883109370068992, 8992097449587598444060653689405470615498676304787432859917770074062126910594295903021286838911484070577119198820860392616619944300263038757769552635079296481763207950318742070587697113721449381313218763504492234036833077768244003541779951974029583788613643667685512240750445989595341947077257845577846417240661858553691675371131417686620083606877984434540614291772981588383480922667685698326187422536379308239058415322981919428106665548503669388751263344112946479321227901491482427101650075379575581843184269484220369636667632246230608289739405086579930177685109223529531514980961740685323493130526890699741350128507948422667269148504392639856147420322955364708997539378849189456743736650651487148600839448703712555497339122288890322364637979619330004764052900117284642648066008691871312806727067150917772140796201481848609315015555612897588312988459664347063421305723403694703462412923032777045078090835697600583152090867974851034171823014451881981184698953661646883962428611737313909816002223507138049465587630674616650597521259044407825349421650438910001686702891084230740696316600497975016539502191400874485273405131322916460974219318086154208806014417199889923117234818747571485191426361870782077727172840297340871695841891857998015044341084023000699003771672915828568408656179049237401150299496064577889360367263892546591325357350488266814021098818635792599164620208452933660767681435175586443045498774704701021862218943531937691937371465679287392064026128551212768688052678429919906529750979761886108125359797582705880996879924856271698810066589058842106360241951792491169694886095390704596520618681532900844318111563794866307559503632012554030151005617478809874727968853847440674332606533344530295306208157527287965827275309719552690511948799289820902316081321224135489422202842646713423469586022378339457250596687668034058615235212406243510629106246256170639848480094532540896547967778455224100836256344403081495403180826042772831259332671353991154256030981296699514055638975853270646574669733246952349692751454311892519489098023393240009966894373515376852272498746586646941712988370261911692764419482636148767052689536603762499057055449289825746725718999302665866229930285087915152994532557172937169057430000595659987450900633010164006116875041778037975662456619313052571733716696205290079842278553889560753312250050704138419785111098228328062677847381947197330992036522370406999931803094723224781968298912544092874178417246444126308369035366413133146073294524529193891790435085565699522208690245225064057412111977910410966763049719735058351832703046074426091873629751269247722713347568104091363013668062861796443679887424631890098223470348800183363238969599162501045832099505037718506118338273221974594783501679421886792096848875764931247314395891899191602499388687360038811957433696125710219950278099666907537125910276669977881238338956031068452661341801959385355711438179097390915417038468279728366221735125787198178450848177727311890684116835190965556619227959399248929624927700873948274684533492803563271835523568469038714060666462159542950371755655731064052893380759103676800399650291394339353867771721892709872508605170150151489113879198337845638837941701655459115925186149040241905238118176469966746351690232604890040825773996515797667854847046599257309970203902527401226019208923613116677957526814634783463736665491720240522524945013097991647967538726217457095977412929326030705712463937766977582040394247278972399660441522338154163667282597624334404964082758772212247588459940482193109262304609440205912786639956216519942469839158195837642249938480163886911424501485287772781390742034289126826348582214063319022032623564176507176850044718658956675178057274919349611964735037338184882816586383668776965890175917164677217165043939557821424494402685272605900362206117215204541495730490868075495234234369386071365724150346786441706586016963453321186092461571060348523223447281761464059881474147992726701132557897817815493903896159109771092312872749874900773017201807291518348590384396358027259671914822432566840008585626787371835930258735952622520198196045501933227628957356219661786496301079422165566507325530981750195828237790227933456095182986426456319582237279928032716667864553562437226802938561449289702883250361021622697100275370854854403082069417164160303130776701194677728165768563586744988355051044938749137830176890756298967312660344420511400322167525005258046483464788499541800948505680433801844887682721740538993283959178571102535155851206730118107930172265643911522971112382763059412254985560638866751706779608934899689382190737474870362148605716558886745385859104842711395414064774050080875907404109327955072245637645586974926602717911530003408734973242969132922162864228177746251473936668194740967997552682231738246324220883018105952817785967349597656277559167627721155168450756508090628843001795555735521391977931858069461722366925560614842730706585277130345523723488762178378151899170654396605812382264908247226767043765395988667802297175975667316328440809814181076557451026582468646421346878613760002510796762011173040430822249615469868663211031131683888090818071253082417202386924662887503921588883469093990139710712062477022925126954577538502258905509503650037221272120870783708070812482038437115671395366860091525968901389691474016365630649612056959811632331905724772464586124309077323077213808627365651439252685264868286919467193953908732808207398621783484124660605215328796254422298858655547538486765158754546982514463693577325303514528594770664623589020590274642077616165763963611263159603552799239563673726648675938285049060071509665422295671874026991593656116871165964708948938960218405162993976330807972076238520929117776809183106126825553390471952161408988166703921641129531868849306358145823280798215341736822247486638878644660494331608407516270216345343242072436115168573579667685515918389049827129532399841763067306901183223645624127018862753076734035878755601928604006847616419481195353574773495762371776682036744908998401979157561484117731707339834383898127620974080519491710001495066208386986279939348286382618705743886144704986769663504628205115278183842261279871197654640732785948367422842981715098638655915583756683158922106870837996381441503125094821558716459266543623343249091547240943812561451169743102744589128427153681983162847910982824537454745726825853388343961539731882412874412894117794958491674899548371277040171225693458321449572780366042239951970869342040052623228251173631265400294293940628278833142328408588962020333661546404080253065962412965790072818197076236682208555454781812926263231005203147013063883388327008284145057885818834540765854891134850582442043821514679768543072774826415625753825646973159890646118031982400032763630334066664237538485159130898444752342309462183564451272970339794117413180831200253239698472604777895534829876363555449985781354198476970601162278530400716727320714154966592656877079993610532637659610211453156784442726839751707376501898000703383487329935615700267625825388228168384927974212485368913077089535722101295276983347100447751165003407872893004807858070453719633833296403872447516491924151829732626965249884810344158036888431340404611321868914881252645939375964073796046957969422191129995516168168830545535644728616351491719379859075160323409393908345703229245523568300529324356747901605706619974206240386176626636726444022863236924850717333204324932592833246660502141413585382531201683791176644554041256724766611599726138102065634615385760552689598207111369780710946124093543273688130093407878926622747140180517406750134332822149329738435815042249215368593464868668257471063150691863030121251053199870825494716932921503334503650403488816540475951354849193650522249461623663410405532799762988421088918576328950712865439129686331360615619865221282839094249253362732719892446390577582883724763630471376143858702472426711634107839224252171706204558509100851354070842999444264270393456784962824560485261434112332921105645043983089261404019808307874556019471988551197530973808943879894372511576660695493925062343568753269250974117429709793704633195983981511299629059890575922914047605959972948330014755693775922832725095263946076144275924655786711655043021687849739694975503376043725946297200631365349440377819238612874187071182948731028384704919827951488909350785932264286066953320742230461548055001500605461351366430652566303052484575232)
            else
              (647500843105742528682843827790420517588888373220922591453222661809614381925945220855481168021993845010639280122769672892917894078801938534074292266915161383286984085139245793976942227967864766439046342019868796860148911673102867382938225910990491719806673310426576520482570733900111857053369091196061536233198106820436756983666528330840396133637619032885787714580156075474944, 155248554996834876087852227658547530354725075833526418867740086775000133341305405488762497661180136304920999042864475540172938854931543672446087104181888450242804941589206706621038555915624075770979408506862448168872952140483419851988846525117730558060678604935531273557739727428034736769987268147970578796605075946771233234370980882380805220064795874191502624203351480480644800874844198402691947738648684939604790372480440222418370958729274247236092028946848177203937005987306005081304766696514655080447648280684126853404602567193425201369185631335157484934534721772336419156925990685388590163769432970540011950566965701783014470746967702754067614510815801267623519745388009870728002979074360866461644515936460968975451309469436457075127946027565857908034616556561455532745208929148565233999227118613134035744408901508669751713100752757784205499586350897388105742449943685914547024639777975049620657832413046479845161264991810013862664535577289559081176829044867537726949901688640343707718494221492076606105522697105361499789985828379773968670377025945411316157376335252305934113801943361551367140446738304004492953816637893231646572869236123321832272429599782132956905911878998776849175278447890397209446444415872588382091282965056184838912694576635741135035844422848413178749248554904455879593065952392823416290781165397687160789322560850597022071743635917088270920185961363349872679607042102987172253537445290821235761311313440057075001451118962198044209008894777889548534630934135025732588588563994764400023567690772121758835738821615480176834635693193601293750135100142714130491938229255606169371765046980413925986816688168586591892914280735966337643669188626557867325664036852967686883019568041200670834701368600349945794994197430722680404109636538593976239954818668443087896535270733954597969907160445663540294952786273671878240894723315360464298787642536796961307450114519432256119129280579521663424560552023099508812309312109581334411394936176221790001698384059994666322580768388783187454026303479759486368626238274771388841917671452105204417186576920820971933996120530236872540956709715754202853344099682035379213019943220866848355673718202376492903400355459538228681473711320483613855633903382565920878746305906046868456089943370578228047212316119317370592015532700337865326140643306058088459487638586969919994328849004356471477354878543368383070490022703780394870929693797494869594379298965460639092648840639862444133940568739021283352909687921469498400584777534671998413763322238686188696253074153085362981787771290974644428710808637508885652130555097108569484617700046015449567189736477883069439927087427201302042282775694606476442161743906010178435480133499338196006408618005773281032025230543381178263852376930009481243633509994688194556180064922240847364605114260883634600259708303005183978197588843504162344114357766896969507614219645897172209130893091569051105329124640900474232079614005178719923255436314974893633966160988868711530031319427216936078779764177131874467660875551235979067079450408961303684663128610202211239892167090795607451672727461126659093725573252218535768679926106707485245718815982495844757903806774755201401880876912532707877475068062378723845635122870674176661339392928077292891334019032799082187090834514342644439061078441204248385530763499691801929717443722933792724789182319431653138925588969139078323717853329330050586272460226165548789728681872801866201167205921445812701046186548645911138363336096645615502568279709900843134972731847919795554084427127807332174656961259203572149995032910330915544409463589804195475049637320749647154942193460239418203075551626432059267292881584285760917703443533579974340959139940478245297406235539297362979836255036401822978634206941996332467246569903756855226278728603338317589127413712402648099792659010740577724043949236015098985042280862880623830272667890507222271425862137947986160706045273930992775424278731390931015382583394416663118928887699993816188562051334657417550208399720345099975423024715560800742851701235045681557267450702925576822120289897960729774294464062175951429527133053862906728482537434303860228453676959473253854021801006673080709144756141572288402327662507434668774187745317258764295344350297152570210163380735379958452826751928485345991115080816490631196585426724579136306621235662103148000286045486506335501124732061573836469675451784137728359804157161099085283389838223528449438612344297109670194040413488914514996490442028916033931163129628625863366238593889092019717490005046016414109850263906863071603859783333795805363693001070898868575083136570495827404616705065999873046041897592956492453704134811280231507004514844354677868543242191249888843089495685453240837440770075361301252523394890938533298067686885340163373116264517177757075601248214987045125326915063594807904471364740705450113693265567644073649366664100075200220311264073261956672341459614998679291635714787466037039074842958931795520318560274925908021665910640418725297440444797766162774813062104532138044091390632534570744980491581082960419225239280062356190671594544747775433434121977478884088111811832591211604409145984421043160986902304491174335452525601825908610605583192757819450755985988472018785934947133965380780754182157491936791576889849065042883748471291076569079488083264587068389248350133085526144221546855163729050655364234236412877705020512123576030936387549951480504128993978364948008410802244642875616119317312945639448354671410848125523319561016225438026430142802008142317243152665682376517309271154188527779544337855390744908814790793408435802968833769713313885512831562193534254950144800035869929735460359876321131893218699072507851671825367968465912977050225044763841173504955251257809315180828284800663755018395528640799762601096596926753924180796050037153936819963644194873404704468179823097372752321057880966291271887548540381451710932259426867861615188064865413543925601794030230876521222841011065512375343659945374705169965140274355161002566847894956377654164859232603405056467225577334501987623815160670639857438924957017022986832191486778128148280309535354927717575347013526029580802254817214378890805366301631150328016355589069622352461899856809060657482887332767614114501529510276537386693802259950816880487715467166689212010092236176013131726410595459599336399131622098949519954067878654317117277600805898796146331677173648943427397362306360640893224485437931021457982857801864470015064569926631208898536494616125615165210400262576679962409692950374062386284876879865596514676436014601864900017482512469174002468753080422302246192944315669553495771424761913842287185797308078192790560344563728142051150521346338145760726976267558330506905985841059677210873173275177295444074683388181253183986617403252865571824089988470948850546118362397745539985143151812454194163836414856830222224184949715312947759348141019190207441295028054788954045123461524811959215277890714531659718885072350832162011258494279791798533319467760812738327725526266555553573563837316772264177370268454860331595729010414715319085899636980621022165525539076231077213981512781715690764981932863921785706015437525965523923518859855779443782660639231172047220294388874446372551684161515813995023595570293119718180217056635770588344155317740610578336183463794151189935628805956337296664958933531670116825570361180987019991476103441283811772887661264439967466451466709555209260495679519004203261611739012689761951431863145483128407559318409639490794969353045900327197541900995145704948694058178453070796981097689487440353201266147470092625787618211109643920508385454007971916185157381184029564491920998499328158732655661186449503513784523003066956320808891790594399564477482807624191671145690602495106262391698080159080606614831849784717014139855634694585839652757128600354864203318261447808786881584552625511184051527745934825548156319524210445741513006333701986084215561424380812206022744272263364352849693276515264837237183556665267685897677969873314698423886551228259610884605089051291472146383708414323618228752653715713171242754730826217254268965555919755873207409130321278687871166604728446071173926089758740515606687178577480929776906725943113686562910634482299661636490529769443773936769647195366196047762317747398858366397668248042505681049127203093351661167086134826456490423908341248020036897558284534806751981076480)
          else
            if y<30 then
              (6361748566784790242389640888316076147673090947300265266774958596755611342067345771016315685384421724815508758121399197530586608581367887778238421605972846335366352740110029185997195568651344585188096283355666983463888875186082301798501282921210888083536659114646965334072678163385995024592450491707503904717599281161122116983156036583272655214327255903176249266332396993464434748732604416, 76127038663073543760363385006300514564605713881030973877300635634773109094536982440907144717201136856032700321008091899007373721700897739480215786791026500750008695985821472730382305308988267415649159042589807959024258496523506931281920621246303228630506767045138873316664209177456011659091726807274641100006876232213680878304387754686923470845467412567846941506157197125996587197175232093088001431488324226987031348981151603219777686079342092533650982980112439340861052928800590893269859260154245082085567180599224129092475917523189563529859104947230429539758121998909919986290222646849691804418785934688291006095546543752971640423726194567958229345438401681514226139420943434304666880561102222608155384714590353586335839451191330318919375088490441321476656718661762491278476555981742711017029221925501265296881237494610298923087515904214232780750718338334782191405331626874734528516024700943798993975507727665916179103881036561518690598305680675440488599309981388451096492910126382846425108155589664031591031285240370409741566032178226024252208955270542719561733760131842983765264622987217134685548538867935509586655579534799522656024188494935275953678383441218155456576446711337948516183722443185575392035616966804332464089410127447847537309484834127253354098646498125145057791547147467474883309874589558286774402745473654482603623514069097000624913155838691486235729712513131014158957920544594020960678993534475891171195661620670340615431025743186283675437553562946532311416649595651826183366327034515077993607082467084001449575334073432208415039660026707296527487466282731469883977954424621165181773781746491023107882261683404434388491913361920988466271265486520092072743113956856377736947208630180502695901329965721000762729661390142461326559372918342518967102926166017550118486903286702442572781548790095994716971483785342368548616908388140027533045420253346705080781842687454153559281221549710462712326523118485943506042951354606123860018544705403229605686722332912132829909721581655326747388991980423168233709799686724337867146314510907856638668546380766031479123685666890404151897909973238338834427859510491101941708015738669395618908954712557100343373494559161582686443367850400885073635376791251087308603035744050818782810243253804147959338631782756659177525842343168096272329642058404843689303035710795979846802266636624765336075306731028052557135931605503673288322049030386529616573648781063733460300583956859683562506006366230094252835885173514374472472255902470094535209189549555643775586224856415540115119815788274797238007512637775262534705167367809831254102489917940309927537676625486635431673394978674593759298954796460876524426966333019905979632709671849864669874463591454451984557599359604630121100626828575722447806728661221684377271754300001462394575663490252943214117260563119802490393551892601249468539205679486718011192924851624810439940758706117723014045067198111168388611377095743669146252516233492240377997109436346637669463332018792663753749867708715607633935165663147251240795962669858452593268645641275125047723197027228668436478854190147801408935538287200876030342767964337514729414420686549078214742012997790031646132649309270995246589344772028459438081128442489415001758435536783419670215666622306725266594799434696112033451986615074350122743172542788069835585134642272713091774527123817616879009896081327397466409725443851430525170549607467853684625737038566149046819885979794295375651643100481021588483971320946832113380048714032609396639841148909922998022980409982197209471658250989180504011966739870284517214183641753647103392403757784646076111316256679840843142747782777050599966681174909466664080034230063943669385464375188920832375192919132698935043189954162523478914195420687113906522301235284291951378890381225199708468203637704226210216953864673001526358328653139337186482188730874243577600484211308262701598383704445492197147123161096284348095602014840609020821694878786902410428120992210496715303775703861408600137391578673283559131431426370482825470820519205651540913499115560440732352211193508289896637969463916978940595049815834280952100419353053695519670432003046148261371851825525562161314792616897794231910743570640135827355324678515706054774815673132031907350188165935797519080179417835558529442805182436430898734451494752785292671736877291354945416781151886514312710357441393090742984061991271475094539004731472503748130198358574344133138102498171120895913874296592248098888186374107877204394247101960764649449286207083514214556557155328115946584310290700483321655658151489246567314422919798029653203308660474871751805425981512400431666103023120899088063162322215632793587257925563161040135218776092123624680837662116679519293980584881798418788942576797606168775299435953495784835281749924796778636446650349548650888397147998736146235167111952745545648810405120633545920133135554882726760773255716499633387876346972157621906550158510323707980362791171155435357864480447019815124514683522016800607164805503249804332281264206017882471193843170269731793684383579757278081925525189542333222165440347911957885132945449529077054003725508059896173819996345433451571939394862118546893440363516980851034328490254637689961454779532846656156727363830256508007324893322736819126519235458515792124133398428282146246180140509548735932519415887817635987804106157998342534373838091601718724117866079630661888495289337182951406929609476501828769471344518062502289078912418042317592238596154551014693954382249880514918746578377621020441578931161976180765953539746910342800974950871220676264647185237295382498665157752854594152456186790687442633509339289205521047889354114177213260311788863529028253073907193561002267094603769343498930229141033598834724799876126596157389879420065248269300881319012276797909396232076828752903328597559028026103410893933023773276771608026116517640658727940958232163531626262628233853276883512498984574072936835652353965200257503234401201456857833702192665774967601350133287138574274905256900414467638115983405603040670079102792401874318398465204072753829302160613700318462907242627019548532491326367708803179241545249252943449015205319429131421611026602894450874876248422058691471943729433862996263075936197231460263413921816146280030851325122432466045695662451396529661690861370043624097588337815768014724299185525818576637863940586990732507705494126920547304788698530679435793512990667416145868647052705984780228008808153414502747377355121813266274797305398849155087760548832933066903854736119310854145711337858574380243410825163961942291897250191378312452052730086675337881125807324270952709160431614948229414598039098864268719103747130342668214580873883463957639298732204682637486760762662784262052492685081160070772149749232442566735896598035129804586091576523240509906081337760667534426616008759295892030422834627711307946318080872533548590954085985714005151684512046497174774935166823412502952707836135596415529311373489712648603738990064684378348749284017516190573687433762637875413264603976262387160913180460116687061276337503230081626488974713761309029168002754438208893284496158671247600028084729220467533011543504386875202741545631498355767328950455795769003518763977072337954905864448705800027988301766060912844256653371973400194644932712266827757920057017875605920197766853949517254386657610931304685024509594681148515600121823775172006213151224181488255975783833073267693263569896407958826831502183996307878395691995141709226722508401339273518899453794938976058541780526483004515011796834613838150454974918867914335259859331586474884680140793765053273454090208990401136863349720708124006111796605939692885863512726451537470482121586599372621908262767511971799063790926504285998858757934369815048033904334682059244208341402037199435315598849268051031918336048674607036264632264428996636397414403669543025643256620337593659957697120951729808390822315401048970929074110297731221866782977302891500599430043460771941717207019892413177085195435464292362639960012935874267987194819100137688710411667567275466345119732982566007099257967824266320791283824354639696797571537155629028159037657855286778485310414820025192159349494176979942551874358430215834558028832315543692992915373399115480551083619067856942772447457837056)
            else
              (53076167522064939395861921421831186544718805642229490623973248254352670702193455130574817899705346856781073144190166537110224209002265005690580478511573715342984351271817721737986401154952295944629173578139653190436425454198701230680916499229691019922015430592878049486413322913632092294266876336694159203669939264911690418714672715377607325948900630827372022859285856608414640091572192698854911770624, 51667482266386446216168996024883894997287469107692875307751158254067881575732593576890242134161317371937811759873824714794106634729432183808565970595948039521759433664811082833501081523424437617089147789149280535135576127591951447920889655229790075405642495273768213977555304909181684414093658979492495559036823890726303448801358975884378102365014939041162080831143893290094649750803951415561190521103798580596978572258174986841179831073191372357285108342593332393069062652067024686266885614972677877692853766623893170301400110262827539074942484206004613043248269334258788619940052040179098118896613491506505538783924345792588602030275899708730405542081962776898588819816140881040019305927249243136179913012774138119909624783923026227018045147261712958486334066707371873836114504351065832120777445741182397078184947785044452736105886063337464157453979784445776960605903747376708568237404819342568946842578479030062309222645335819015903379993239858588931592394836978173683770464116711987954935542522459406940952903722720446913325438314269851879929826274967215064411144837465834943218552950445665491114865373890801757199654330568883163876459460798794012757035600043930912092843023945951031241470522199385822798841296984503672592336532359794410035475541582490717666351517356884774710399959913967785049669434008141023302929056022219054616086957894850786039018744656289627652607263610600384641421242400028089243465754892746025171197487621901899973074868548503554067910713616809992546949260928643569011629877587708788846965131362062230336448618306232238024652168610320415001539955931924365564405441423665449163548745772576615381850371677588124986626434939717804244161651038161749090054912692947714082824373551555751759337868257065908069154542355337093225657282624365688555147184707954199065607711553435767876218747113910906974427537516695133822756060266387154636503885430998720165108142459047130034169851713473404121865194008219814401518907348550641159849504062542617196511128259385099129280078214833218040488140881650900857487881324127596855004037369095456904350374347423623624372101468401871240625632368876537054253968751770573771144135887775609333476108284182828239222274086259672625235823307479312517895087435040772114270296456244369996049860077532311079082656700710611741509131178939606105065601538701877051955745405141171544433447111448356485221253185334678427412738712917060933876322671883231764555931324764659331901533131859007574044274266912081404859706533715522388577563328381553787710506489247418572958001305182592600562514069096860172093883566835398062906663816624880988293485624215920557656874192584311016703253129752592184182641340884732152590042217988104375830358212228851585231582439521945419190464020957396097806014497736044060285050827502698775228797845754428117719908028709481531460205511931273312307274547018332795024788863884935530445333583379286508820277085724036253170417367020618990253468278493338108066983099080087231109847547727355406702392293484927697202702215114793826526324514444936710019490617060205203611732153051884805100073259033444647284952322718546025211449101649369084386083937805547010965559692865011881606811504705301649075483820776547206924015055094340259138297859199019484087092702331759429109889377669493426069545645808567710218057793016374430232005883026723628582656827409194075502392440772683007242714906000600250452170371016127253851983542743554991510393193982673080894341185413553610814913489649421077804771479612838874553911106196387813533552365295783430523544693152739559970052558312289540046308595296874175566042315412552983180016035832693028557330144868436996085195688908452746427498514021765001941878797808364437830158163536504436543748099845458134490352389552522424207071086501931083401499557864850265562054884051974118358522254436821430603227583649912512629415160984466266292055402098455984077142224616207048555219146766011995354152823377871437191666871934953899882904303804532257574429106139102798762221765915237955183029586097141294307562452375827548639804135544500907255421182304389396463476853211700682058027099472236040896772111983199993579529332826487678913876553244047103471611850795231022920974371241108970376082781122746376642622972946581308393823257118677064010591061750145660396117357469823397828403447936497064604987054070256331941659496254262779689552580808748004702442328084882868459982598790140437356546815558627859651782003131588420755074222307129039761045482397571937148711485396434775903535830746289664890682497364955908802770184644392931556277316307294132851368434567946332930984758462998119695060854575682390192107476416565596925401101434382199351617694619494916324355244199678408875720249850026308527915799666156190045111652866208142547794764609606629661226577512614772545384549998158878678297206513965565609038913279290870746258193123595836622820271197975304253671835304027647022196207630082991089114744049085971345359659645236849633068265386204377083698362711520255522390371712658806457853503045936225822400002774028977427144956371249071863534497065920334287034211249593536617025155660481481734285485319106148796108529404430078168711364233457616081745331775304273916744538710734880733680946977462905146613442793111896001480065877801876338379529011357583170454290883871374842511698762465744834057268167848972836882161735964945159563022317941956274485783636988948613913380635778962164817021439646151801290802677939622702126869243583752689137027531930368785625801447429415088886875783614521149001236582631118222360117441441962906949258950685480046919275799745313501383590691848032726112449309723224449166446433578384561489678869984529267631051484935829574482339770832135285330476341801010025243006578689472321161589299154018714812936441438395304162271826267057579390688523120718993022268522372583348669629327925691052408794459964155001426691035710546006000185986707939645171201425505890737240370244579101608739019042077778912507965999921707550177385757699591791741440887691626162587327192867930699312339109613512293302117888287594615374104885253284279275850893151269678782661727477237764041221378848386705916519037682754011570478330676229455848239220496426239701041518309727447457548849268405247957896669342187633139472735353811676545729255320484956719976017907335959954882580983058535465329168249826767338123919525323898396699409232130929299822130047624835890438446690610252615579942411565128205599139177759875948426505870379854025163906616517871218035513456433176939796758108177740870931985654833054074460793617895595333140177575221140072842182075509097471009799634611920538575046444207720260182819834516059944021416763908740827043857644315910119634103301236543259790393077697802089342896467189687463834667209966180281658743666869196685012546526378584403218247916212760039677479406970872581813159529550579413133363070772055928868234336108391551351342059916492563425844696641477978165494298043850080303296593388522760300656523172260796905911284802128661326296521970363888291035694840426850183883252115449471419562303805316718700471762694358625114299470942799321243683053866520468781841856162364698168752115821793304655220823306773575973788953442810909180292677747178316243319109320090040260206646100060992354223110920859342313932660541010588265503130042970841196033743554626649066440798744866428233350105237255594511594900475897667114771835222940880134896560601356973517769430730862727210442919465972811147546577315771311419265845790839228608260263519726559726444248689139590507926867247120628789706199427936125937997045519478170189252033431400713376220772294615656121212793864025821366365531071982165201209768751984033416281800902729004756082246403257164144587151706167408511130226092454343025105749837985276352188804552278622059419930623441305692864215058926880371397073523502956628965167405130449397612885525821603427860702449159349850689914130458449085599392577770303561943950387886095108322354963569843870987528095677562302216504263695038685692631998819772187288904697627057988510107496204242401460517764908027741683011030481109231849267579142397618007541852272508312473259140482785595576665962018162698928250908812181986909236524644154019004880240992298538296228271064669319600275456)
        else
          if y<33 then
            if y<32 then
              (596109553201377110496752526500164301954440276955952466192882804066790075660757003915684963366178366946575256751096191532477989107509139961972166337123540193590258182718355999740595752423900653720783624660534060629355044593462805252490036506436661852263534722533686023595956095937081451575359697602924536239453213687073022794002982747687086775217628984203967007788319114458304201822789121514820716413655175778271232, 2948935856890041217365595014109237458034498345727550384446192763246593439234325272590356917185806493505351652774530488626599988542909500798361453452367248196841108660630851857062474885183078961808436053882278270319740706867055993739768062995314204678245075429522033588008684679980849371061522180199598201370279100848485099536046951433436955739612900486928313225199143578854716983582916144329622653602924261074849580531468562238550446267774475475072688244171297477645775752576538077306888347775163430506541740794287526195704429204835506213113838292318537644364047531559642361512881974958523927382092087689429023657944665484467814328322485428352718284278430439165709421290018450766804856401508051500509046884979979098386293555060640400030914424045623457937948099023589545425375697204062518116517766288241295075673560172982853470423021222783767233274112320324848455510850676739288766348913212050119982535008923981484022298548008726087322715659064659181401061039777226287674176248818482598620560414195284458073655176813475730954619711050383490842570216509246901460169914691255370037391962561207498547486265271219819723402922548681193574484912728019799576974176716325360029339536409835795849362222835609010207945852296013493906250138730372807964465944241931293875241859707800614183341874670034978612635172699412146353876760651882626013575507277209200324251688911750167537321144081057993798993505719411801457850161427791627583065231612097840729695405409926722239932300500227851740371362522412520369313258344781505355972607654291882964925744623961120583273040135288585411683345983218008137580930011935134283502916558504322028856880367940826348535404167380729285693301277247681709081364353895222385025445791052823267246223785324878130248457250147009720846502775606243242293629758975205208449828749672851187055933845601366972314128478616649250595940083411901440234562604331211635346907149668683574873272735598639172876936355011475351630205694472863187492123484599430836840009746393772528387525773407925802217588676455138773606509117936619923565281526268221438916815653821269138131582380296080079976364152351280300959039469791965194063523889830380559765815794797280552704522037188172618932562224672896793819275155763312354191837634309803420342572748779433653037584286273998391625409065213014110593700773084010615137777693473754351318277843537189007077977873829147608101741880011221845730145473766875293952130085610906778993185886962533603206376558989838355981662436805845251775208045205152591718347616502394932247802609511423875795292817961415668511391938492538405184134563752258086009985502999531496357599725240354675012872783544502335010339553642456806562704956903547003768368844245783155536460747388306218173364907003159483726755829794104362682915205564445493162305814309354220263336015657031705160237683102965869609200403585378940553542747795722620639413534095097367806445197731229571086751260708951786534928411796684654427107176512271526636609942481271853240238417805386652900505024008389839105084769651254796582277542943574075237036807304067399990414784907326072459893127248644868911050253937292966019503422558460347821879624772370526446604274405599757930959354025911432985413140221941468821830630317015626194866147574309452630884689042249549062806411292423470807865642414735755029167526949002311344663033890056955034349818082504204752384074906809839745816586371466764277141154618806133165375773394618554579125971918504102521879857969370782272819685881276996222491732195659698761223816526782372607365140944132785479926362640541726277755323108317972023339721515243493284912784310967189350180219677538310245089939722179302665191732024277323877813536500201066852126612653787079083062708616260572636074946631161572479074335623079024569647892421665115756521397431946395001665399387186062075704239558636070242875180975985507170220217476860690583297675984924066679494271566668539709625495541069558583362703667903611672765515276622680550327884399241326169718212222982366129070874094723816336462587508825561094910353271118847372243920692614321108667583421489854168999485088238375457991547897083689995704696880198950239754601596705209517147010810509477608890399412996797654001011122461740337839838592051303377948029702808541355985157887981392418892655100376856325723407394143821825956140740187573967017091462124933087387925023972558510371987545073456262826237681461694509423700076829671876621593842970610996516661340251005948666165242292545597771108211732979561837095087487553948202359483599978580562255651566814954033213235029920061909239373477737281015012465840457402510797241475008709917428826524808843700020704670766889797765725517409540021840396585525264188140299813882381933738349270174448887211740496421352044839071278686809461957111683513876392546527449148084555413507171593672000860398489737556301323203213470469833566994577290045007813880668427316977972155502164245976380749045635650317977179566727382772424210467305446897804136885309100842139185010381842298963565558079275206350103355762844446869686936102763287875526273354140905361351140675253801263670609190953017281113340112125712687668537702492463251294421490161915726719732328685898165556656439952742013044421035673595086962865354236253483852384019855893037423772728727994986671317010120076980965381820407943102047697884207074374252086384559308526650557926875899826390758066335450449182162051071288843665535021499121690710346256457916834712596630705851127789470070913748912175981992207768597704736772619609905897930172096329357551065082525296633172860231651614116880038558861068652553935576483667721798506870909009571117378638737590095207174907108056683020187492158037777625901873007889857682161030904378253686806647208010150935015083477747542046594515459578852487979668026287838920608850410776790918604822690998954296637151861597739521489936974652250422925740108518933350907182959035023987132694382417380241817676681544018494995043420313004008251842633540886665194729734811232103119388449953489929779168825980508211124596798214508473600053107897864154989742364708336434355009107341883554532859261197135680768481980375309419631628592489642938093826366220894079731802504245077291767785131545609139706530468865822176753627001487410821663018147975745970857322167896100828950161620388063279315246624861908097618743295239229456061954106703436094780696117268534006604491090774258652973149599156612038579346718229287614479455054081515925845183147150603152633838199790389874939622533933062229640574176839388182907580175102177123658148750855547925951475256279302392335438116559118934724293044457365989792047705618003773203511487947778422855543598463093018634423642489259920725784168803035070900220595923782848575575964458182924644229899452451891695403664073390281893683679114986146851899049029639534670183965129253638915748169935073694344069084424828896807066510128272929116118849626319309889113084504469853424579880383276964219540428643774502503032449590516795213173337158386644273071475439564922096638406780495826771365107211612306296729111510786196242497629356606849615230724084148772292283295644345104878078107136364506229749294674201037224674109831365757923745991235169725606911038960836752580106466924539760454815549706565137067541577074458185240361242771299704664045435772571172976703858557329067152116551118298700231890755880407113094098559282718582587082093214560489827809641036307045313283442874317034897133223888924413138953395193603915937341638963909197163416106252906286577067758701839522237627784198105366440118153959952319145887108007661945602180341723507849980276590736954502399640419278279117361767500104860525348060317250511081894684104312460687059323858934342366840322879569538398185684379019974082478240582511535510766044332766602734181094945416272666940529661018610315670108277840891373124989534635550823826770962413175827003884770245380633030633494848713659025714123262176686492495998226207705166086922568442292802658159299468191262930326876712284399827254846693455454727809172068496770331927491906077917973541457025636670944107320348329822901061316105899617508563242650353625727193077196659348982785819043135845405708910843342213577843219179342105983707198259200)
            else
              (5926749654543936273181232610560330437854594398176900717354073053185747179412466498237535959662926431669754554971335619831340876961169203684345138985287877653403086511197753016174203546541059774757067114987899660044569551535976820011059677937662784964379293336172685522088032992239791042952967693236316529437690514688476338933399736944324734233635398271798525844926968558179223609303692911396830929132817258020467942288071720960, 108750008117261021598900008521966862368374456734479093798659184332519564244378017835170508856960563365653283442513689133689788650850077657492786820858991967226736697751391397492305712402227042352098706936050626517619851464426777012024838786243443996101296150646323818254362058340810514614983300477878010103155339651415472921769934213506596807029403497869499594568915076820563941165872330278861146114054674119355388387489650153856031768126700688640250985784650178193766625688349333206955787213922078893681688060627515929959410249832908021496410556936675856147246892141719057943284082184260913395958346145252170548872175029064632139630521972461413429871185082888088651272753483618125314681303712822236915621279218761506047930905754236064057973529899993375591688012502931046572108519428667807456041263020961608745502502985337313835168922380281281646033672746061355220540065427266786025184788202728009464322146073231915533498506163602497138976872205741434967709355072799261032486825544531683775150160062576291587756840381994934364993811868824534696905641670794559679256786911477845482579663604601135579887808524763583888928387335665605860203707971189300561784680918697586816077365185010701606146154065817442364823027391543409963382155611257953260617985575764474634079372616203512986065594557219566799183823675713931430472910195575171861800206105519681731797387830904408789786107826302669105601529080839275871224266879288746451593409560173027407907875465544888688444901068510404102791948192624752030636618823798616179313289614265131029813274707948679349255894584894166189429183915736379482765487079860107534982019786169638130188181999813935949605638583318724182550485494665826887451336486596926949251271572717961157902962310674023591665444480389422965047001407154302188527949779340927174575548154332417931029681879473830896613614069724262787949143249116211523570408009968600527703362336435277662540028312530729276168181279602976321310329016845077834603514859728949717856370262082302864564946470519130533846347158232928634036213063545827373303566974059446741095419538340982266153289554475160007918649762415265510859291365122527027899729547158468925203681795508422223332925244065805478866337995699468621539460652305834597176234486052721246905923455650781896313781207325896824249571812888506944818291905608576382278253970734029559278669051808377494947365679160222759043947315124910239701020905013927531456736526451895598234494349495143582819249022644796876378709081491636170493345093931174679508724015235743624762480016998609886513450156674694465050281681554314583445815496807969148322713041493972549046902703172637338123100446557168857366829997629192882117510967429753093112801910173615515669564698491249253346041213207798652370233425422651471425852405619370165941305307746178301018936237302992451733991500843024492129189558838147428505462870797500340155100330328655609852935383647334668568573916427458564571736713371898403992664928898433985371610231306159400468553802487133747916640203108367718239891533490298260035183611859538765878227030364583041195150616518968665933982250960146384930501127821005078729718215002729984401152244751923608651550104798924212769132399469197269095752370401337257519413200068981195142787405651138336005224176552306090796277688362022587812858589183853169994853086356726674583366414821820511235721269937810100507324737549896638107691161901314432592265390924395505619425776504870480952362276356794178460269051006770935147615185235584433483287961163504846486501924302724529773719754879138091613028524408029642133194604458136780367113812153865356775241163484351380381258190662668308200851472579239131604224120667965687867570360056152084945165836142513280655359271120196931881667168170888307872215714457035809011360184161514292123727039946075080597787857426947301352127316207453486915498484869282305862068573669954292547388050564117801408858653344691123030889356712109403812631809800718101594885096901647563283363597624980386355095526857998361844450528616149227879525336016737171371338264394475528207510241834878627359675862621146025156357821889682839056622564036691117222452564262704328769892493871386310575586954327688662522960105796597543238904828487867781596019867768854704549038983409681582827269146347165758196729923118680765647288651502483155306461145021757782399999603142920880422874800474662896021347869112550366321688796230448449237123774162049746544619676562281511222071993854181409324934556298596513899906867309474405627823176296771824884278375643737747698727142188065696661334401696910031959016025717628613586161846106662382729806851628005417042729576144214327469431986946134588683838376196736361084370414354198058643288908405725854449826387701766356051985213807740062519143616012701728192104792253563797328665287346089480015995573643214938288047434201982508614823673034000531488197856550708315051180547134107716265396932612693784220436415836998711230806802512622611762078920564296204662034625942395121951685509955006974762965339901050703291839921327516973816010894033669513623781673271741925887534639904056228988360458263330112964282184618011781596535057728173025106752536770733891926425933035396999155005874808337342926398479748406468304910834222044432156038538438941412980171717889425731931631734456254722346566115745086781698946731551021427240095688419078339513516161488425925988101385288343243219407886242758466499695091690645569341326483532168027310847986251375202679610443326601214489173614753514652931455269732614452666331137125342146371481841800578659104681176588309687296505871862569961396290863544580451417166387773625888960689954272697188782137176549711784144667710509279067080708213455512001954320481190621513688151263554387403466389446709479495365356678705166785628743941368476793190856201680554737382182191588803595017325441022412669519412525397759288296542609552997644297669978534893543507305912968671457302799116149614968980329272271265765209213197334436623711286139700525815792305686753819959072659086458975026763883978053463445058999425912857755459887729531531432580101636667059581262195246590499016950539534226415098355670421552145973622788220809539981819698607946675824003154362188778038945119929483464560318090687797033459097411104403076715439533614390818189074170556813137161919529764599895695735501320776356390440030663301255550482129569338804755767574618553003537391805329454328156663297770406899110548352437160574665223225645442546891929468816353771244258707456295987142748513777268396458386231745775014104537615914448865052889602985351635859167184045332829962295397398136718449580062337374498119955818648190656250856406593165993684995593483434738493428506360304174264432100344987478455330435903894833101658106957146999868125152188264967061150741283883473054732685874398970564718464921895981678032977195546442181477440937422871118973019022343589075616551069527945364234168634336011324095764963527785528150092723934567450187703292559639144875123892330659048286758369931268333611404380147696757015942827460735486044994225226491057272676766593145648967389915738783798735089187976903399006515394506402591698860441024409493229212898097294334174644959635308547010889808611996892850336717728735381728212532127010481914575226491698381565317557328387236503819553471139423500856826044012374489555885664428807837527920751242692758141815026841146030157436200346073761922532942474166458491909163942050037372954185904472602021383136764557864485527216498217433729604525158977806633590242191046757124977898314874431029001401635575393580900529744212047775227208731291545482841177623872762217868145313203635243992501802007886104724318839320719013551958133362560784453343557133725165243826719166874074092250422416827021955484784117104258829657110938205242796297376324288117176027040783660771207417698438701682712578357411296953914037873853528317170711564154716283979616858629221716100836195358745936375245380057409876706181611325796183393350949604553721672937041518397982672231453908336522240187758057915838082094928796675271172465641095911630670515523548002614906181386240)
          else
            if y<34 then
              (56152872089454946334448198897906392017977445240625791218107837549583093709302200033177672213495123226649527527448325485467838191129524720797910721080536920674013479939609926145848995620137295878930330032525742715631345873912022157458698994312777912233844908629838987860547076853787275679084699939691693589762812380399981870431026725428199439192357962868185941360082110407126078095415873288939458092924982732233266968097317194430569029304320, 38823832180805558268605692041722761615575084437749543373524386273757162059654159921407219690097413317899576780735010271460763845920100917618326608836703557304639271156773065861150331880009536252588570289785877086994781538288628744943660044067270996204114384069592254992944462986190472833720853351595069371317974381698426274712420799924732485952870981417959760007155166408396261196895362493650234990627617260088984897715750185934686645616778023715305250318843237577357182125651811292152135420055870642387366816114265510517608651998101591595605001871042554250618417040883636971591907230571474307780928036185955925395379337620993798760193749733617348693059948130714841622254348374421346309547599266531152310003556273806056405800784250437360573140439704423232887297373352585176683632167069019980017125385848353005980046750936434406227533553986861636466740941971570248635195040251554462783136996681161428923830124406304343791024969478276649568461241892593948628651315773548801172327768549929211260831214852737038205413077950049488750045218030369460348879099822467295207308267982830052374879631797468608583585611106368107328069260448993247421607199301527124522433648189373740577586446095633905735413662129188229688431469353261546234950160576801872630961073431419823424717255205340560376097800401500171752105120338712165816921484831866005293065609796084923800942031557578680037920052861314758667568842164618485241877017601288266319010090941823661477682056956304154678943891364206303744752232769182121850673988399358342439275169280726647289156830557250552332902970412286142657390061966800377119604213270573476691606210882727563495237185685212504096974051222811032413476486691798154893099689757830738252840199863990876120148546997060906660067498121533513027933601530713254043351063759238686003657413422473840930799161942118712996679030342814936865624627602305221550250532297789088696653390109677495706538577932102057234595328418526390789033225336582269359501843640058395729174223612443509954680928250858121894523454130617507959153918187900255684528299139524751562194676327373214994458268454812438176295212681451833175159663078107289049775229201827487261049002461653438487444196195803700721852926948170564948778832555240090926674144620488831926071169231589982114392992434152112422512699540109871119051274801086511666376641954306885623224765503472321778774553979027970167412698795373386376456801381134422823280739403083548557635684065381870188135041994440431891132765058204027248314054097909537809405378931749980058167767816858071614501828195583210533907181314774998987225476817605154068987099949116369567120946990837559463080931626301953450741220948999617746197869080233811617520479958014024920930954661683721347263240698139969110759832192738401022873030099327908572472841308883493630980121275587676522172152344746241762257487532563600297586142675427921223225012782846127587189938766587074278374909313672659083855128799364188607965558223879213528827159693878731140968934667269155077589504832572872074340774540566484399732817092826949118512467032172017196936095217949290883446394591521647041009944105871507913617342314568849920430035484051003057829063750999928364320990397263021006911496901673355468047386949363240164377268948422390691089767242212153614942687260954695419153926955697094061096739372086927155904835007869758880875519326885115916639836569556016335531982279161778281047968534448782623736593756262572561450562378854648871983425428686572772112121300848402167176325430876049685038065926212927477081857677466594250729146911491386889460253626385518280675771072064820543265370323391444983861018095684464794130924099742049910661230936805909146581308205288892031281489568260888603220494891220035388176409000978080007324480657848682251082331840192575615207411943323822691425855046498666481702201115275309042651805454268979594640272809138663678677031794605306198131797437214406451788948367872234248443364342972698422611989724054275084500661045612734104940614649834419217629013748719828237164893160661701737693466602287630128029676884893704152270481533808460086515961807106311788536335817352715808425214074577189212302857186765313486415344626356240610019921778275326212538626929608016294469647794524659749020851931550556915311493040247190561754001448214265136336794759041618811065201170487357647980103257308752179225583051004944514966817701784051049335277966303773239941409484317050763140396543826973136580627427416779266125659894906117032468412590458632419204147268384321774298736445351873587518541475508132630008647532658944562072799346900386836963279820579752462363637089465596465399390057749321504944586608832219282843795932134728530176083952956320643641051173411215589486078196069984334551365042267360097357007819763133191717198846709317964945260599825047574517311269351735785303711300670533768724529069267258665111279971898773672409770714510064538951790175580268298482840325450041118064353883295557500026904121135163768552635976530960274876790107314664377112591355339575121163506627153531612609524847061813081529979403110402663847055245611821676922978676446270693614652787631493505439600436700742018776374232508233457918639004245908919543967326689324105126527373666535399877569857286398565920808282800458226780859333625067854619560362287691082557170823725928740037680862632102016258070540590962510852779928223698213112498262704159550518346208258745189405192353785566219610312127167985622922756693325756429334172080604124790944484382531696961164255996021071152696293240228555826306774859914729846627425198831519283802035665590489084014396894891657215210397387659556464627292013706093070730033815006520966193885003939976644656346045449980327403462967608504945434340003411489194380493524369372295424200814864537714025693415582774272763542159500300597301179015205377473149724474828949561747719934567654441796307837738441743245189774334040004682728415120466440477501957587249329851179969495457574562607837498010600231918934192011254615357989354324994519026950235542889481902948503641612600574417353540950565364835547674655924103887588617544081841203613151586320745793513119245287679015355059287881531839506083572364666456091342111267376707238758677537008393246049381449828552693557737860872840631100198006930193936378450927867598549978092211220024756166752237139441115705210765431375001528683273914294225796930480767450095276755982300202080178550759367750131728092747719992329340468731581787946890871965126620131985836522845382387735817382748808664195562497263910501567790681769496440372256228516574201615025762240138399238182275196296405986843185466722679391111008653782129320790089635967713954549096269631677872447791780206037079322467462367657559648586090424361055132967724038162540695131643270746497299687885927720647596115505362048643578516904691196362358495806201921543996898890357135405215612274931272079363050384734798889475507023640741393956109963404505258458921884496683920061898090767902151275374091684072744161444453417819833690318284783447316486809956282237251617058735002627533608088543602515039145390391600313860276392524094163770806125286602871705297762666789485717597817474310957751538300095840312133106808883536115916570428849357456068621454675922041182941511876973085205029971778243747905290677120628150098924570192137150145668577827556731782427318584228275279320406888206743625905617802862039332603053458489007801671805890275449538744652906331143528883035885191283378271543730494465464709737264679046386499657103120704121895591276028849268404579942926942101697620604101280448258540633228813606323258958463891017808317325907151589253448505610601424895146525270273807809783932297992744619356430059425853505166716001870975413204177192648870898021142982382575118214132847022066916617810681514051696807375527780359555772213306219574059987462873861517542977039967632796028060989969679099985136184115748334542725765212608208203463446795887183492669012046270955520)
            else
              if y<35 then
                (547085937775527094571043287446514593446609471067544187851365736285483990309997301485196478093853336236084489093927340333501744793352706568056387342989950843445534421119455930572393671017988355691089736274932176583791415578487433030448017563185115236323213644442423979064741838447063167481930732027304396119151260191994350674492840198945930376771637293564845978502690299782987830837282148055924866834427092848832334294190426110226939888565324338852397056, 1669406480194367124779109447940808700528769687128607256042159523845493954141484729802670989916557055702489269240000254319589679792551589128854467731870612745172056191105113889094592784101639772406148189127566541158986814453542267763209414962896622785279574881776818393564224718106023266487781504992073438120473143068359958070685777773084435221911999574551909064529824383618919162338257269222745073334135280677281615503943123751200055120693838982235475273356128254016834048522608245594505309810969076776592255843752340984943248325748935203696808989539766890362651140016215130541655719633596052208786938996265416246998471175254859728421614514704650957885764957853553174551974686778051752049824578056998732687946838599679293644026493819953465048965609721534402137969002284288193010128377890363542241999914038775165163965688834005818843688435003376655700098750171067448504670576023406505274675590302415716516803090356756381378011634333993034425051741477316816100902138183149312483655620330396925725272209848112598639387782084032271326617816618133032700709292005424676901606254753280162740505348430961442712147430799267468105978753457635614826369531245863083300934935904648225557616858640169708993202941552193108618652829715826068295440814960509837447820372600220435732772575776047851035148660709218471320646986230453446163452419106361452743475657827884347851973841526798361761794820461407567637611337116017324945082379105831844353840807161783710679992513305607826273814754634196397707512105515744859326527785949001057527922831109934679266973436210909914286794835369473196543564220538919025633329348634662181839112706084624694973462107967244539124347132328300604660143694973110335700629598175541338078369998157177539342134559206226073009802042920067644866671457230586123203816173209689594719635530807042077911424502945661781404370032951727534649791989201844718710369617965605058063341388587767992544471351899561384711979355891712074724478194568029477258103558414287959337620912557882893722719631426326384163814398014838578187570362767213896753128725460453560085918377365062841603132680403495116275497727090854163827474780119073181544786903686045080501058457969281919465756827080211536929320585866214710992498419685196679789173783104805340436562596731254032937675500221858764910057200213368696511994346036970493653025947135291508588791860432196364177579236751944184810243660822470235758190723837670028298060411549271789335742909818346015104780732123936018186938683530523083575603696732778600258303804285600156711774478051125952726182902461680948480099954954263468296508995590046133654910551831284876673191165957901919140651744572929747300354754532240420511094973591890033999241252826524912271550957517727527486211365407776799476742381276391996319484794787665021192186641576015935306360891458476113392238957698276497420259521103199090514594405311838200467377994417596254689228857463710793710941004883303586216212289116881979030622109373009203977000727574713260787823339801168906634022530475989815004776163377086295092786060721443101167044104670010069889412924571863752249308896114833596455154262906258995849990083115257386526419187557359735681184812641421279747991695821180433836750229042466434990502793109549018171636130689318388510482892105082074913636454456201327787662227759414008177850333945404957071206345381811673655271399940141684249649241978614637186545086638501616921757536181000547328284151823583459527659379355379989126763777804534869817019061053185760372479809657303966356902270011569069444440885789636552882477681723883964727360237539505789053250518007939189022963910700479045713155619908609415406068929975058242846113232609240813531258740820546320998191526532877719005814465593320838319928111728538357838912598462983267466108369990981188272369012818250904458675248470991266375927004796379601486758990632600998873384208789432657964914679559733596718600218651041424929739384702465108330958611367374040722455311419806665026430156028872774442675701007293360705208869394948103867761207828107330122720192703868930177753644314978553580126822849863709532205228482649286236278774684016537774849931819684177635082409083745839088988354306896127749610795285183292346741115349340550482927669766399362427037569775137142083596219333930119827323885416341956292725330763554120578273177748257900408436960748190674207106766189515838355418734154835312169206584901162098433189853419258425523843905646024319496170892690117294981948327412288606896696877023080491032417183077059436131029866000457760479688550111366169222014703389082585973287971932910489713102799084142130408192299738025548960209089264846460606744164917642008589528629756887826619641135709378831485702786565569236672880011601118329290673877822657867604915478671751816166945277305300333519715478251347752109398180283564750037318107048966189998034276449331683737918882024078660783432566646722257320488043102241729520419504847228972971957561590101088104797809000944493632920835507933221336742479011327083846647833603890558879463633058719796113146452009291376445015321128120768037058727947292973748228380605052739460387662389524985716406521426446566419815439950087012440979018589108094131282600447488542364343822586613097277558608161093159374800242861451908562549103948677980454601291896690081724559610489167159654268089091007504418024630125203206551883689103921683875596198174440498468457015871520801310830745882307443734191927804458937529008700187107102927663552282068471689795830870501788072612847693114506710328640440329182753826848254807867413762500261477344744419140813382879675451997194830327038273500411022836490909926370301605996971892855683274295053822854667197704058612002622474684923374838150517864321813694510833741305147993014070358688343352799683931943354515160502359498138802720668684253521521865656300306025010610134597542368275096583341953598918535588149132401945596987734258787074673271183922580369889909123546640185515976350360767476991989259812440026122280256006600306345082840771097054681809088839053096081701753518960848919376674833403791913884887320892526129978988217290280548321082424158591756192221332868518429413364493947742383552652885566916904140811015896386315808677437227576214423703170336719693895779874785927875572750565923223860386656900753530927010988138839391452343734863623589413437654534614707810220888568890818037472500715622866892423989741892003809804804827831172419247579282568195294323403786058027220226146027452312686363328896936571054787729693023851763252812802072385010299808827066450242839574893162394165885794962582217399724324403995232178432388786031474433390952177005045749194698254551727204570813857484992359139745093137220676307371898081283463102279662727000550694940045798326223661863921856616889915684366101452331475584574788727508742050566070756658156115219389154383418398219602330868934511076338067078851813540422419634410080820920734236134760126477305221736993183007647006436341460471459885988523674187730111739182198962525589004708588447500191065619767828742036692184114011795931337297088727809125566633037864530336069659180481121653234480901894233245651225099993003607537255007532832437359588033083897251780278774540634152554888343921096110377207111141318852676161516023649300385276832792532820406890302730522164798196809811497852573597650176046740157607320348356812563089466949580256941344656336627941449256140739233815354589146419354246320340845942152361677507610819773893705935771115860947212564774485218790239604334188804428140290580768470280080165398808230279725647380516837743313526138451530513852375792242931905922211468435152674149536138369498230268968999757040882584535320878380164089091571512774654863203893126312379886625785580480963792679144798803903346813683367936)
              else
                (5125560004157648799633539254156382016658780330944678002549160407523082733839568483182681425406456170619645501148755190043157846188926405124335620010954537606224841027381838878303380855597152995621192444147474909086657099186989886445057197959623454381468332747448719973476004004739626278016064010287494778203532286625041570191082851489560576175619804194871936275099525394489419904328763426081881477151490426008086036466718555568746280318941043585303085194408977891328, 5676661476374035913491814443125900395392586729031639964378630794000113379595927951688674115388997824152656629906223055196566355945758652769428677666328961974533413393474225874632915190343694305386915522876401548996727552537171661158854734626069285878418039828625717555371251503874916601251323750157678162482924609427648255014595808891364368272638639404055911661186187743838820883463774793998807225579070510402068581337058397741266288925725847633530855451832729909597275717557555200484299384168800956012734541742772280781235164317360999842143994795160842701665144055174413348465720649521944303291009445350653694522469590140021080137584400815136820596663800385857933772450016491255493084998943574383047230042563013616624509345226074677608757120854797642012303908891450143341455235553409188642217943300763374706451221005491505542990765432656129801381049167536150635306373689307643940275113623345458912972976363917783138102846793014983709155887183332282124878613712418762140401301903435692953755082907046294256436330656968745656731855191974089048764219890013582519984215990679570507420070487985590177058103407340038346083621142604625264330249799632909132181106772685392388336064223908408499065859689065784026903190262445136506817201350414921841295959208532374685466135814448143540697125988760270345106623048700035111822473780820235190920098239832260677724100999542683239622139590479255912137461821542381674576927128946173369672222099643076094667611774385907409747404160872205958186332238649781283623246995747076968601917468995543952477874713385993556162855495249366050427667583003335503403044749119446969230128585789858121488571748805138988921851560448531733990431150865636405177470350399143039025185736373247758741481542220231348127305545992998025445633390392441496683372177426336619655368221968272210346645906007500197976369868389740692429687376933203459059019969887876897798437931817309768359407562554532894989164095338713362106216095219476233775595826977658495515110579411455966822376457593207531426894512321767982839895640290881048518049782854151136071680840820782944370267461201196441310375208751860147555772154569576875753777089254319478263679661547423124723349213416423421903093278728952040643024454746634570106820809618189833945769558804482595072577544155120215330133044291072003554147365474595140293924843920863673270248172784132506758372131783030143959097163814784647062782990804097217826115929219565651834127320173367578849267739187623806076240660644397587247786388769784326228995619162045409664931489444292030166508528594411785302114283663340706755834308908568673004517328438348901692567819478838352857442426634639043497428250904602854218161775483855676001851654461124342203078439069462963666476399976750727080169908142399493345264298665676946498739970992152765929696921190345003623251881724430382313152699109254281103191372346820861532605656836636617888126152055882711480003419404080853539074309047738189028334913720748228536558449730895002548045444359645427217786968248489586144025065404299003090780940436977395452206734551357189793482743332829403919017061460397918414113592065727205782408158244372423695062898161240372066553548850055909259049628867932707344181174258062989788777214806082116888346627126937364199041799115783738384948052669073175680324631288234895053285430706752257425676893021934623198859007989643915725248442728293140618496150648496109212581086334444237079094912202076940405023283383016229620390092762761189718478216111411616824478254170085547795844037888686385203116564697316058685604784069844578744125739138011754194347820481884291399338461495451297593351991585481909176561778730194917195781143188705249186111159747210895207834014891055733854163533530243867710182716280096541878663226761979597933626582300582258331439280957176087597064323470059398115050005206676857544247937262779867101270603907039455182378477749386300002389630882423766094819091064362150483102287025479153055845313205459350594742492173798387756199375844257543960652982065042770851844100315106635880701059876173664852815080788906278867991377541380347315733455072611174976112807070578203520066254867033461810039141641038512696604804819368461704185522188542829667415143407412369823800490718064477807963319362451033530562161875286962924284962995055616062545954243766711691635436480387027806075149960918692018511591785003961957294756110661916278057505328612927456510865020576518924113551234327904084718754466202232322960539433152778263670971098458614963231349464619494255437753883136997528865959866472685726770277282216374600979432162417438159381926311100125734092252536264077680394826292805996083130088292943154900953599308256151601298769823255944945881698558940275458339136676654284034028667376286308591712122754620918678905974523245522354797364093779454349234644371206611655454413677786282547013128873135240780077353829881539579815120539267099507492554842560464672261844018489531225499510139458193261150757038209109909683417492010119826233252991949595091989232631250756475377772086321148536280294872308395140973875148581504255777852376398655119206819355185761911288772397958914889974598195278179065771637157306516893292940849028023347630596530928610801311618311760443837785474860377581528273909870939471483263017365278762793268051032835957171438743301646491184695246043950637646072186211335005113820631387602951263117861799646234373850226768045742998008338277413622306946723860496335406595166790572023841367913710292183396146426619513915037218621721594482805414935670471091264976564399949896115697339590445968207962892013566836881329288490684412448658293735421481956393473842668728523690939261910642431361730544400454190726610263472086189963086316185530097568028122671181516544218932773936139542313299746290169244775159642608679683296720566934734840348150032440485122146037496586524568085583072349917027616656597981876858547805011238111086128950735699373042518728891276689981085690324940899923740702010723596484540614620974329814159702415791507030264139015402854292052943396171541385341508514004144825914573786799307402487135633207540198366839224041226719902994251897110166552609260011294659714331334361826270884754561603517653961351322895100307835785380295273681110304109746802372808824900100081729366798605971032317002149243040750715730728654784424400348299628372770666960768188481366571905245656849968315086226648973358903480649938944871891501736374019502778790088004869426742643464748892078011316264632920529206376969860442927192211400292029925303402802303641229059318555374629859863008902489640889305600488235908049741735186756012071451144850889750989683569769410049453208284946027852529113308139442710540548887759302820689015120915189976659052815000771775618699763481977481017148208147107641665530851790591540279486591662199276892477404878813449050653554973715976405318074999143064513711410153477294295516444527651044726552257801039290056972673543341942401526715489132654776475354251147934445799340718047552260199957219312930215359778556221439412258971283438965627413157873812216264582956521962028980993713496799476629194940277157974856143030699352328633296167326540844630579114617628807300710349393392120443773725701243015106866289850555721951887164983966828654200384959279395910237376769778645170583541789889458584974059337558983253672136398295500448372743885226752185789952523209783730553532972559364902857819615902188224074262358449147661815573963887359931996785619697421534065874889227337908113381566413392174547247309085272653029217532807184976081486699355195268462188985771425495747160768786348303887685791232724959620842285569991020281792351616071492383514346558471624663487176970519270238423580220851814334180928190470061485368701919172052717262451442236626716962761132489560245247596859754456522002061911559045621689293822776886107540264828148090210097299456)
  else
    if y<54 then
      if y<45 then
        if y<40 then
          if y<38 then
            if y<37 then
              (51943542678512190303636990692785462762040614980282224009371177845993756911820369206241110406367424871431343581887131974071534908531413258400411597300669587328039974028925822893242194975584346341787277611723181505562898528581879021459510141142762674787790928031306330976975208787027647648481161119009306894695226958168441811470823747693235095028766700806291590877047866724817302668659069754073380760070858892822477742911804369362518755085590120095395585505138572529303061434335232, 3635409664612379111615021761574666258998642420479149164828509514502470668047354459576560313254096164642476340209662215536351090610108122748806758213733038951629777826603437209230142271977920208575445405014508079116359968553053295177208052041000807400645716413099417954356688649663444635531009466118412069870371931801826772778722537665067884384068800046834950996915496807622218159425099840372544610690366216896546959768640875969784445960933191846048314168983099592341941450951222870202125987937434109816815675698256262942540586002588454823928208238418319577823767566330318828386990675574664634499341246050195329843878228845554321022632984811125625117291964336233775845836904852037464146464138589375219555078998768351398650191463882245595180451774344561054786459215705638549360436180289822847300349092561309023907159495115520107810257969205871205534529393507562381996214618558643990183859163601833308378333092155754569803580384182560113790926652802448353737177437838026771487397048722502171607089137489589141937298829739138694671784381252042390597398561707476114443859647863296230929581599105338895275238426824651348682131492175198585294809772176542648748944935086801500387725353404288991486178568656874647799083074832569149901144663117402285620132981197821462247064522958329513737638695847084632500548503762996821208094317617979311650688598546829593120160769505371466867364004756694123305008729815430331069353553157782250127890339122415833273155554698709092234640922059150030039050532388079835552640128486691676129661126202743618643270475881229363960145382353396801589107448680611757952003708541515325024315035234203044094681278340007771707431203182159588432191729089290703442750517731570031302950114414398814002933752787751117802444440263778965509018250627365985821001430911662726210331186314966134052699234713803517857119813214584213387163160499908915890775843582011762461542599002663543450105078856651340079919714673520162747182455146038440503706217176076670192364983775653884893304158022719234209084689103173340603276365176063323716503186936288848168174162510025335097529950950463322254997091587471751727251488733551772437575777732627435300053787490979956827221783749501708445779056648319080102497220832498602872405986522086964985960426382134953846479247143273998001214222827993930751381882790128726269468960802078849469144895966626949517972943384104193203135039416573278601436502834656291705568818121297103402284184078077828916096706807944886901566394534342426840958255337026555953393302820429726194634651520337765644247441371233847885317300807276887843626236889179676107392244022899659334712925539299512564799335882771661859041030255354619043558987810433036510004183514945437392030044544709937189021136329260155179510072751858238182611252531383028398038471952750598360241389470325351700534423407599232327937748940878853459158464655210094615351249716015443699670798772220702683044623350681100981710240296545572103650742327989631930929915202222772649020156324672044187970896075627168450845405733628073245391019572851486934426924937391819442861073222251345149286926024157315593792149369829744049420710775177331415906082213230350504627657397433407031855105787667570060068036339688758573533506958084049875516114887195890804415765432522815821739872872744120030074995996384079069705470029516932047379274390168169995834438723573983252031559798232387593336883827808795001175662438223631588962047842342272494750525637249663318783801291780345800842591059240962773313244133498451468430433991587876429990672088529042255125338046338746818451799974568387601934423508066432595247304159983130608625764231635394304132391870209752771196814134488111946638788870598909430531194664738159347823253827890758476928106058160351026172896384664092076235324469846147256658238321633839325825486360036976787637700030438661506769094820570548711356117856407219668368667295362088758571129636720737250217307984792679369330665527067664292534388004342469786227895514641089880407044566314244334121800473849091271428501294716444068704779375272023755621170071093174451918992958972483706423777349922694626192707074247415941243278680876261303598772605481175957263171237642394861074364491875782868219805385747319148907906690279946030890504807271562975259311269673023055247875484554631806042021765363295561063643796601019252883151736305357294268275610650396695700856295937550995279132489943656723418276003227137869962569113503457831947424966938424162148995218977387772445243977598152683928810203669129393857401409012093242112944162693293385788428452416806271218659470772285796257286167175278971289253373972559259408137420093005629771439569413879902939474501468705078415593532722953407063447991755976813786134583868140559046450226061587221981855859038065596110632966283633003885713143398533659419531133048536494180911101815576712200789219774383983729148087798797565209480780396543085114868481873476291942315505210565971099470867856657564237422598494889327435545126212467574388991362827972378734442240868616332316500018248936753954706163998921234983351031722908022568574387326064284884883163487301433960165884369968486157098616949728095779307535538103646545378213800715134392788841456092419177726274476455587105528474039068989690426727819791894990457209552340672792432329060413340473142921102377041549776013201079545165137792296559944916555921680470282463623531839514800588488408331811066855756607158065587959992073105222982092509481253926232848412646482493048526662544267667000911170852435788860191623541144640625013618495463235415376216002338130669033989102604995544611628202038774365681082227513911132034663741102842588986256268853694832578827967678087898939982934924907720060207703054908266967303163479907728970673822795934478273138189734083162496913154399646668034324884637803524223069314796212992134611464858251693580587384037394790536259382880958934564860694727910656749403338477267253260289386415218510972229882186340413316466649865729571704535770293714977165487096043323391546730072103496010952217412101337384726610364690691937509165488338286364063578912122937206085259644335802643477816181102025623464906254296533109460407283797662620094391752687353545711564324681152213418904718809731163133538755880536260082366643570041672560538668565046583101969739897599821196422610306624004616132881748918900976261122569277877055460064493604731972638680323006868955316376972436461281025217515985950203834263513903546095777130025960499763157840935739128000845094948427234950085427908605461130097796305011454717551347510120590527289704396576561441729309786708174737946174473327992858518904074367423179961856364325387575226867376704335623602364085329583484318025513713267956461828242500479979533602053995328912010012593815668362415264427833770356740247587400620318215481818792083661320122989559828922073445937553990270283846963827047158519028843002153459826122399203681052417054333691119048003416542974492900986551993964297155346401236225664263166761298599551277461166043135565807650289109999353148581157114355789715430581993767209307102197154905127150463923652548927140230120390932521184002484058618272758599483511814719499766984108091538877215662109661481641092967512633669315392212345275608250452482471703575164443788526894488493952453403871620595376649464011953740612736780589178564498777605410869323602834625637878475456509533460251410677601102189470427624366727024638402199561040820873741779163621182637855401229236080467720988791172497599551775608993294672866697146866467457662617944229203284630748625472095036125850223935275329699860997918039638788640447003510596865109996549617038943935666078462244618304926049184844126682832242506505383090687369474142888643551662784947316276534732172593553316669213314679816190027986477246978394762421437758453364420425187495564823470082812624433435896708736958299425502105452380771062631178242524146884943434232833453579840720960890552231770864110567209217182188610424457829206420377408591899010580396276132248034358093158253410963386973475932919615730426724036776241643332778968342558905570490764957607578355988653938422743884386052135363597394703123637467746672983106421570753368390456817242817259882718284764025730773090148861636303381902712581381926108282085060572354919842434357394973504990889408443912109732374316373821453531865827977797065276266141005080057974239142688713058467453459699978450398087239141290703553257273846342483829518489495127658599312438938026881050156018874416399206890149610606072395981491112812071689781427668486017318600140774402450146266057075982660459115541829814108550996632377910071112441463214448980733542145581511277253910752155723170883846669301884027179227392)
            else
              (5133996977417571251697375112419625824808219597364746727681432552818063062231070012141273542745414418650837791165582614417395112030221578129182685316666307884933655071331151942046716937934496162763667512497198793601885816909019225542568425361841384683927467103408269350611286596988993225268382129352392350755292261781493050755602062198779355274837916309468968155425705671469011369975013231435287123169488160044358607960158515078302470037279053150089264119116702416896, 565317752698737846748507044368196005067879913417136419807569935927611707391823846768365748204970895551708610925686121765129263397211862078914281071072831326282012607619114920841752403390184715471772701812262750751307215732311577430748474644901371770143605670444830047090203970528142011610298274471700689654633660055343935285459893820961960936901165838353893430201373196677525370776196649219661701393896991180061113514891834211890118609016305678271896188697502342252530821218055633776072130119341602461367779329507654713689696913504569515796169423904078630217207772239342835420255953997384213320053108284763570196866450390061528816061863950268040118974210963469530221442800572575158624594701254116976335603208794255063330929969392827043787440856426818216121524540941535602225161365327538876121881168091204070025358851890532997387313648512473096469619612892242659008488529250278303879781678168934823928683080536157362644350041734762089658266839744060702122009672156348117772146860880605760457769493935733432779042629760336748168549249040410057012728317872223074030478769969433102628041761582763532457723029488325828280232760634322519471853911761037539720693708149833037537413580434369825687265485879925006736271792538831275568551382881018322134730276231636892651136518892955054036021148299163171153474458131241972692312883860945402720069405576492627030131802253893962985362763575812881888699026607111129979191774328623589651139865123097498643448251370359941652077076729414032688411022445369722119046813532000793108836655939810332117425796577112369600087720403478048109540221311626800760845923528437115674155410862722973192081924711759798800657017694840046961281422417538782139832343431864245014316823086917764892859631215380601311093818321317154801916788419062826442317494463069226022485099853446225657596324214861816381974443816855942775655761181148436655042890326699420967868621167944093890771707357656534646528049319354715552880764604024959351336998097451256474988307537476514018015380681490906085003384900955536889670479463361715742776408980159729281539906993911613360404830164653997102445160935889665297301964765451417003740486834869531719038793527579233639967381356399222063881321148608512847174721828645342552602792337953056956222106594036390607768817540591861309236939286049744731691205667864818629539179902187370664067917312456992939350571259087077181850242064033090763204259910752363548377286279069893747785859599351968041876962794392415109543015707177520538133815104160918199196984284250539120969461788908975426569327955472313405253309974441077454757584928331438494073428314775886428448689050017613127747536159951714615989923941045581523865886940711709520172742382307076695680654824685190429633700132256428838553149867925436751567140588593750047142862490036843626486311377326069560455768916616546495753855402385105664201677953024834549717442851110708046685576371355636173668440615073203718279383074034814378152573294168764894641608369644798104614913621428769852491810241321656075639010168435277611113518089464022594342458537448121328486702865252201821580340263056960499574779334127189734652113694921472478041744019279217031116178574629949906531514066945989224492494012358835899241304082402541029947675009384362517819342744701456930598603749485569766930650303978991913171704133597178902224643819760306099536454295497392569713953443335196994902410697522908018745704347141789130335455161464091548432855824035853459007161334750649674710889012012664996827700453388023901878438173325184732176443739987998524369207510852971943836853291942792151509923088566606219036674081842270419567636855508580944298150818406754263740929451611636608627482012725963120077718796907331745838225649999220438367411995658454823910315924602383043349475437364276632242812796160618204432395640422475455712839690988128997269458002905672795440742959000011306043495388982889372140147967271381715433140451637738299806737594526521515478478380387714134275601813039297455693666675697149356468725355603891791621275526395778007405480546895507392522148747123538366545360473281353378202321235115953852000976398024231162296034587586066112946658127313981691136355480179682697890148045035341896688913700883579351156769849889904484116317368277059805672081669465930515406558581728455823687635611265931246438304403183058792439230944442435859726187584420478518864418249581919511650465630002479999290804450900462545695923992673560950639398754814921679551613391990792361615833495368803074581617575516935871554367683206316049807375265153864041100111467292168293882188989664601198347693620534187988660522161469566689228961614124409689120650004316770087583712825120704480650678859472585169755420707869325342525503139732665828707683723396048227741405282116947162882617808476232780757612310728010255950627972651773398272048798836650493671377016003358774920741022226702902218463857474409479429447197321616437157561377431788885562459915722338671659471440694643652123228737380120855106075256731593730386945006986769533962381278809793027164692505290611736370162447840606612688105475697938314223200062551459727426252530930759459529933896320778808237474859714998382997778729430841650199359840082204286049563525664817645892636375128622911156400183449499056806488866944068173927896674717368724372770279062123096327799768098517647197581197176313017878216862687894095244179342204672953032972513977916879387223436274163514771398851058297637385425065949725038876602132383297604493429301538402336439283533183952340637820450520491476535458671746868685095127953537348348212155828241338504078443711254129880219367922102158700688081617795253745111106213891812447158588436022953201471603405535230693303663442414406033244042530024362228418575432268874134540635117982937816676930715705800085935483283503046656777533480683588329527403910850114730555318712617465802850342917296239491782953677841049545285380093005368735548305234021361400044174034182386960993806906325026216687995176134972729855998121007311545669656343908101536242052936673330529327961052757696458309011666155971534783336180505767316215958555260452243214763774292457703925913126400987232499223445789792269759610296239185950218059923232033998955865527577990470328204357151339273304144907667534507352326950181738457164272174896867793349317036569552836576942867895885712718486486479185153111939568635686648102028897031172258427018741339225532309683921228071181113945777325449722493249473880659443066090287850922737487348656710723418257268612710615072013604710026363802456851311682301726293117879923100190032036600639923638867519461033879453936082203011344151417491006801527977331465826029529352317922224206716828592635617647576009698243278581078676675012153056969880053839134345762834823705032151181608967199525931534587676426412123862435414974481809690053772826861128826925630060621149038030193148140346478837349044873928583060136230001957386069759158411159266884426401894966306106429627837190814274031086785984015516578600774654086208408147246967572685924763726668877207561976036)
          else
            if y<39 then
              (688891867428559385947833825046393870950334218684743464236211217227222055668909411615777969302455756953560059221018660430112392698787648296682771014371126772201515955166787597489307826578674662558522256097252776286451252376616891460296207740270213911837966417897368634576685018445953193404876111975513761002779668666943011912163553195031172744228357761457368931463854979698703971078116436552215133920348906508380797131426665765607942324062403060258308096, 25514732732215163333140448800610205595572367162368974728919274606731880723449454553611647270849348005736785260197565892131390596384561119104784038342320089895604476245269082278089946776616241338260663326922336713381248647066344233540329494948471125832173752620121662115736991093060934295273465967513566015896250935161272711853202982071024589362565370643029425992139858344857507805243372409881363552053014868039592363829423852218294474891136280319053117223354313724062693602838205578432398617554047688583592923077190073163243867375483142633419230834499652457870017426440642708083875367526733536629486121582220104461593594534907726883852952644604786950806966271115463774949951430344930924512775478328849672539132667721500533102351397708379825057908448370093394402609043644886827996809095117589685440400459259701616983828143421842045163221511142925057011107277362248313883138536014034889496150494881979485831712354566714584102075196787963725672582297006344762095165784940509166330225651118551593090003929438333015304488739948314152729109724095712938666961390654701010916356940203255912544362309733768783829338532999704806828937767063545183034102529789562527773920337157237654049045187277284728106551024109763427211862566181623456536018923968973138338645232334752780625588732395565385212609572583435544253053569198996061946149121586137751168323465743459432224305166180174140391990943219853142310493777046119988645619057047632918430225886686153144027896658804270766536329505888640504900887199712095750331969039881165535193626068585232716933149786397667029932093164047429399745128082436153535907124509319034431854852165539314265342656268627777045494840997195657224794581965504629128409183844955353759120464563112558454687997263986671086252648559974406698928980438705823677625086165999857132715242777961312592802643935260607452990881364018785190281850874574349514275967478493580702944217419624443153290666017903233418724616731183570988167416125460731993051699234253525716329262571158181950299091250428087395470553865594456144126406740729124355573025553869119660300046793851402909031786393467706267211229053472736588542882356591756822146417769644928444547470107822898833416313012169524184338547219665583472528210136706932574129885854469120080266457086758210112912325767778640132845943448374559102113471176116303098236966665812490952210256311753102666352309157630785120914100533229945336411173275503308590356188331429603790732613034858020646860115062402574202901096376277630592554607019388196320091136986408099144528232672367472134136251942392012998190640653366666440214523554049009010422650487389948524511288483857981752607704803272243148950852117728802064859297629832771958174131679902241825023164612085496748094327178656704199543874369937727055373765721206070763157214096826094866435156355558981702455768813589712058616413428701546811008514887076725928508388562203172538023206934274924567886420301192231784345469468797967968926667876420120878881696420044727297537122523224749572113317903317355894658842683669007259433787207884430395283830237115305547187662470265615353468693167872093803345058800619758508615220156820871743310093351541203644918912823865797137542770843218749820320013827492135768675105865295272805864267018399749725543254364436963465039694485122621739025758544931853431690706258869448592523891598368996723318761474692109243830955650015592061786805345392730661177527592335779850510349351832371618192146907419610633859214901969460739665854138378455135329729021859878994879821486686059826021187526441638233359546741890394034065420982633244766904824482749294348775504264106053524042403303085443319804182735702836405697146572937166967046048980555967857175013445884041586740971289646706745554356286980939867626616116835637041404760256719298058484250965794621846484179617177036855154202443057061080617060680550989519931208917613709467445631050397180124762376200006662867118726087105871805337400526066617253934695359921632048531171777471133506552553400049224323528835708665278596641518975114769954705709464174584492612206552514357317553469927657276074456234993461924595717687662895189297849311778237285022561761701006838217456811597977262436590271307852845420457467056857466788460815697021382654021347596096401529111817937499589292623263949463133331052752906988180417340207630968019918545617113688506572604921302701854041569589955878104057018866353347355182264171051810961933419593734078204230937902369775538186422147901155577450254198624531516340560736615052022546840189940160268894683995317971235276898384537929979211146914582286643210750856866186234407498979918757604344048795544233903921485315498184103870169459958660823799433132363926096027556039561790836462927735070275095056572795314521094590841693172087476519058359706498262685900123262826292264677665597255822107023378441575408427301978777756792237443106311182710294147583910191230478184692262342672308487709034766762929994994477214510356143433568550942641075848912199952809571624079086280828537538348700468759706775514423785247157911751161200724998377238728521795962732264245782719566190086795744508440993673761225283762924586004490621993534868387656984667033732406841768505552695300811042808120155898447638365817750987918347364792576454063159164794793647257123112225916082070683496077779679094086033821433387033844514822975708435631823824623917491682425474543385367732670492050303242713766738231336791185703046017758602096058472875249221865061540657442296920092425146577041379023287533940232919260980754152273019954456336182456341940862087404604778102634799719274383818649022932392156823590764178728034024279129190400568029684628292512089209781873146502752395856654058776864120074801245850020160481370606993433670532195992725185883358595042515948478002259921716185553990874159761957787268446790078477338983796730214781075204885496628023376851922336836453952030511000667430224882959699974326852309115792158071550862977809794421972076336848175158259501332511864330052469948466046171563464697733424997593242249871933285309002438203498691880395518376861114260494325706596607209412850951143744597723227387887621094103402194718263140669539515271943258364470518555910229840344106845190912919647768442469455194173520584403742260591565086248856721264566130600955116176900259228268166345864058790015448842445907482774375385088301000845448542722700106280667150761349188273682242194040740163629238178618606213999100069525195844863732675255126291938748422137218870584257740877893104928440298374506902274729595752443501917222873185774572430565970914609264115450900746239122965134472622696728363365325857480724815464998273781667341798958453162780308676898167092793755481349738543558102244863431839769715910)
            else
              (78317937924119748123564498798317418168675021383839301804437246615197640330608568855043606670830157986704798860883758488177083583452641746340214705368307676599343391566617939513090061934003500101549017613386698254463052990519086202175156405391688250802977195622464330657098869392688276261120928837282006736255011915870779383978868214532467155232368225351126676516086446771693176985877088882469890182882527146241079007258759338366436109451264, 3579829110337223562030795677428848344604441780712849068880609842128620658840080256892688609228364702107115362038489280116424568198272469967540330167265048400985902644690935286934244158353463800778312699748938020077197991359137062273378597771764441854096669318994414045401224183113281598723824634273575361535668560982445935283990060253301134646559012562003791016035586002203479883153499748318870424462870553310410253352584693969950277272289631440640511572234224112302185828255269562838250367294020956655493970109899362673399407582666325370579131014179657995813969534058568304472040463042025379869340970890913153776144331631407716517522344208844014487205890885498906705087986266389827938316085442899116852326791867960186967599939237445863611363950156766593208076586458679199570535608215398803558839667318900708567630163110539355504785257663617792125456449707069612450402060338725005450253876985514188054081817852568462823096190980148779790319951961445476231485422993361151771684019721076509925185844837212224933292813011131033463762530025609038349261282307901243649216571222059803604121848691600882580334282721048926756058909983819764433373587212478738276960259788045787748355703695201831774342941719316936528435537096218407738244958563619976872040418810482896158884430954510717099848791993339227479472820436674780665585478528239555668210243292010871600867466636827870639707963601343988793227545901318748392211814137246838542531411305909111252429980330200702538219963458381269767084868726979548194705944371425944463624783087987147831535428008617873690592161691294027957759952207296812643996364760897756856876331360807276679405345453087024281112629677869816950513597777570332191716830743162186838943946575381873747170576149469540823355990845339958310035633474651701715889093732026783091893411285959076733876806864576289826974838422574028536340314608482133855569808567361015520727166618142100190173261413181712731736602348871704354841954152128936581723612526360764853523284928756858017886634893167472714933165650576436016285745566502278957120998067205615182927083194086354199450215296007657999304147341103557368929532322499240730500954830931210133635165109904032004595931743124026221860245937187351212878429429900799727812357481087867460064808142932777914050223253746678508813462563414446872322354879799308111248906176102685562429664702811431396983384739488558187611291280566716344583282423256756786695291866791484136235770702076180581038468569701067428824418895626440518692398774323148730676235151377336629847268021909319813566426331666145749501390670803840066065217830519416572561667797152364937918923540158785783009444195051894700918656929845238267233245584372308278951814944931173798285582501583911095968258652678639096178324283616746860436422399359337178186392764763102173552393652481838951522609208448093051303873630848872173396959051754121330345394100501091692231767362029336534054203453322494070751706893645108371779992627573865348365568817061917008051183909041889435146264632852789742399113986088642032416233134703777933187387859122214896970579563530574367749615520518322115019273837415743597460111935309571243366945582423062488715344259453205782192733805073824924347006353042460823598073722816196704439723761680152553662785923933564239203966407980144203547723171777332979752426309481578006148671170659461759384953618495400596823998057025444075954327485646634370034685089592727207709898831878979364450348435086405417211826008555049108441950769259648930599358684896507020324542615028603153333171175943347330960299051630573326623938946413616041791749273045369598876278255066280869592285211330209965882603752364189512685969629810028178051958099388486952835288245098439669346536887866724427874096919217921291509458106663709173684053254211091408153504744922808889167645328511651127739346564666447840012606262631386481804974667675505037594293266388681929411201945688858023686771398413725441582361156128258642210651320709420940690980163134075535207147824315281032241412827058608538149794097179360770324642110706872825787850391141174074924083613623725666147718940645260214810716761983651147474202234539929472702614106683468612987666117951858631245079575235696219409058130692019677551039458090745179062540579242829318150013829437763163732994432002649139373606888797225530720244782216895047339105304468620253231532871428382931582195508794301566944963653045282149976222149692979748339224957425860181519320289846536653674212866222611806065773705695207232860497605315510061330217095876043851907191397440445505277974787490468166644995651670444749491381858685019733205581181561564629915399542224905772675236476015695334372958356626222073440633325700438383399770056957881031028415018152673609956807586944677347627627037218169520380582063950177519947610732942460953001670699946046020984299694497228492514372856182088516045511146169272873451432020392463081810595039926363448789424311004334430241207450778680660689289210012380645915697885596838307916771116042200422954717592280314770889446835481905275325542913339432643100205854780025019364330982684876346316061788425319760607074169273386551313059214296480482701428922517970834141040939193056644906779216013629360023269057275141834454416700743500046382818610998755098346438998732227288981501298967188771829608932084544328079144952351233997160972689710305740026423819918283476040882706482978809004166052651018703724672639119613560830240810090711812013350322061773078319828496173587201582515528700115059689060114311904332528510967638940520281594455255937325107151980859355718341625733458075942676355271516921694375745911614236067002142753365328462585175970585358795749759958894113137138259733557585412797702192580262286932506913708662665314943441616753705730033614111414781354122277886217423825612399891976083058517549267827746134708558253420440440862690907210632414216500576081845157140270407915797323457658285549849101275816468407480026790788208650074386619580742841209354529306141375593219594114348815837843634567314057714912802890109948438233079310676054287640650809876685331518381032116906351468974659692230226958618941429802271170503285921033002940750766781238765492061105860543939704037045907160011291406524235779112171723296762886154005728512899901390531872494612676213242211214708624134450389448916468485218257788768709493746764917637964713329205091596786455159034875624958865676)
        else
          if y<42 then
            if y<41 then
              (9357048296987412224658288872773890379353705182184065462158943340143067783209694092522365461511218049814058302572462941117121630461716263112668790890082449622284178678666676509798932352710771547749809991096773975009432674595093309217596317311150772266052257397205007321566375667518366059386418185798514687481068228349725165865373626117865685250652863748260589872196285070136955398846844737513361655406455964060811972662388850688, 7686600932953367582644385767120706126024380670263034245114293471238304245584769346786076934747678892257783469947606957618517071447321453989827516810741079746067213500432424219622778059964691141213483068634060455854316038494505068612494237404724405551154390260027011502644332994714780657323839850616599527069957451955894648944225390529120006957141798005074547594445808677471106630877614312571160718357490167126470097780394848375820318096104163041969704619386628196450557931138860115673429604194064854950358080613023087770216545116280501206167334661973486750615370646743691273387441517975165872621686533942368210676692130938698959283064417382446759834820243513638014327084175770540221544680099763561224760919044898096829104053474531658473585880462466847164109409741637092814519787449477288528463900319897345339104952779201034557360756865195324132061104586249124246956121878485874602143535685024649296842964297617195209447399500402652435831680499835620947454438035008530332731267204652204578747489052771414635086857758946588390769540120316183294302772441165306883200871293556425352773576782332962405597418463110937685434477399118239121320348500380726664066626533219000518475080749546253826853911062283710626090458683988632654138057531107346867356802836378615694810802731351375030556782742368550060021623243991526755864263423678388283056556445109304376688875285070512842284667494912686713290688856542963347492197088953798217658408144486377248705262548599468886225186717908900528570889418544791417480557607526097396219159858754942282699744748843291383983172431047037184151994156035291220767716630431563601115759655343224415097341912834369437754469366131398270251510942906506472363794176875667991168641231895773651125639950873134678195358948431468050871421167389861994431570147962161104161596812689599934808532778515708906783967537938703700139426432129667780518581066832468930877316060001510722009130651012442227774384644183840582989886866081941616658986641494136310692020015511079480633652926931746142305275098386637386286843278440031533995745325305750792814691054977970403748029865245747481440358483318787158546160521832779838706663693974071742663489333698961369545213260701748213552665513315762006096950309045212625749158093797072310780687557900283059024102682552555263306146936373102521156941355625303099719827633059575929852826491837151950935942342398635826568982220215469239092830911039744415560614479635601075344205809433416346712430956611191524642457526431148171630308123928469977975911300291308436427865060961284809121466553886115059160703275089860813178303030046163810646143080322128485030129636822349270012437770778907876772771149452662037866505800530440334406854084230058177940322472699701185609402984755945604341440383984267371632657116165103607455187138178759277998749262690966962590841423694090285290592179586215955915105155706045759223621408438041905229657763939788742868380504747162971143251056295622307208627433754183814111646886582698357657915927695820299877122824824286069905504721163655258419358152405149831983949366200035216296155984927601613931506395114109541981707616235493879084511135975750498253486340260241135120173633514563311205018595631734118387342288756294249486811953480492625354105781079906847485323616017017639784859952676672682583529350099669945561624419939061465212623065165988710958155875951280080750020661628959087077540746681264786581228493247033565550355370423464881691788866367520736023518220200875770341237822630126634257881722714021691462216287781344348334186551798727080175501921944412610548523369990349725528571383376276764470636052686645764917032816193352450573911350472650120784137503081872179608950914880754732342014431039282390902252908860773179652560927277134909283039439033415479220525207995242307643443678035804587676596340526537853648890105835946154895485405464808776431887825935082468505395050199448169787554330866233548775983424770673953404659989114551373695416984755342867902124521006569524864872927034146859485288603662119953922011837133742945160117378230734774716764220865361398311246983345554823016527651556252498220055782517431739405772544895026150141148714877939922974686581244699334832893294431908313308076167669151688028748446827291582683419664165592575059389306356177834679348742156121158667277310150828744980645576113342583554052425243252955199973268802462653891462355767349181961953539790661962856318721862647799649855534813381385365844274240660874082463603056651131997911870678181568912524282264315054809605724719097500313958461997708097479101098072913174606906987475505492198045675226495160158767212598156893039561797146947536658267050473588028571844953424112167957075445801123823358441698286611644621022269898752391355845276923179090291375125616199104495640450260543307146996701260584913103161210867876681626680649400699356572601555542640890548916636737103598477404413535611790453738841130329864358645523082032647617337749588184168151742820463321573053727304245246097754069347446990716611681870302473510856306692095012337936255013936738023461462087374223432815630807074468307206357156199330505109242674452334170387461594421358774193805318641859590176666425245216129598577227153587407298025661593041259879562177022930633915234228566199718823107998561361839090010778329906943003287469819793040168590858881687798012074397566375068545601633365115984227275994503205223458809633534438287594916186995790307281493823987777206072168933965088245959706399631053880133289404216215572787584787261692777875228790737249101305606090025611152932110709125390642290630248844222222401376274756234403460617191249271436977444576132688083884660290355446421802517442043605058701078838408931742620256489678545069611984464056304143329892442072910678722525813500690516218706035168151378754527508466052179435644314090848125210850260786960464169400514865731567735501718553179449598981485585221012978096309679501878306270767926218493901070366824352793902353118556179981613908176521426511044800799693179910026994586323446419818279201512583719929550159592447853159453371075260322769310393653573014465962897386857183978593677532872662166422953117600267563)
            else
              (986466830583431258456390372406947043092552015824874606373294596933818459252557453197550116534828879520169382871519033221727898545564210868994808347539090832669224334239379970782005368716378636021227070675017463485418959409532323737727990700408509340712164485921015305857591993638045922435160636415024326837227904862136630074764025492064145029855197178217253569443683130424599373297484925481412980360254951095795712, 359767857103076325786518827420572866045189070454690199595360702514592442045012150021438861367335531931288708930956313304981463414566484162620480782740501030469199842012372927341721146495719484223995029275507942714270357617442516261741354523469719865707306554268118254647033491299747386231659437564093371080566971690824265731634279939897779333399291552131430766708364542579010044294010967450319592891656967732881157600435655608821305902590510861077176147804410782293619767305118175676391202719700329391822266542506058930795836991234384139632813333224074063238792408111257380078020131626877751263959752564971602964929594667017837538243883380854341746322305745032080784115100931614231389436149667228422845898676982438912978546642064811551676591007156649472296242410640152973317219913952109454154637874093310563975350971920057837579240984318263839052033513340806199099341237240792245388695137295841821251761164839167063148707409297389169038813096426584785085578471223877358216104528332914577439945768343009100164117090177156438542911506504462818799276025208659006381112034255832591954219915109335087831031678088895067598678870177300069270413779956869498821750296617590528536458687990677322400833977303707490814362822995642303212616744465497389017082460177011903206385833178924898718953053065457499331864723334735127683959328380240723684106604014808024831611394332917339854105483662816376411922181035474426072888485266063149693613454889391536385497278638362712366087239485089667683527563915623518822984128695050707938797539119893085890307669272470162780170711494647089707793356722254747463192392978811732984605514352630503694290318279282695949394749472735202092847107753743892439903122725568830748861307194508687588669326270212284569042518456337325769743704605752022515203174990066328984148652136983075749155091149301909613969833214093094305532640169702456487934614819955439923804264855522613100991760852295826129326031450968359300429828672073111311541632800554520831273601806064038139400710499327768452843267556409523838967991970627960300641028693317834340644301684326040603033309391889325883179822048879536816548187592339486159958402633727743085200554819880134078481296689904914691653867315555351204308294505602568238951550353873657177660711370403000632384070097123384826598278043693302963377689842508977684002994567426488133183727928116745274057445454632017637771709017249421908915594435784959558847525989222018654339440727113492688932696986310644578931297346270655745409543094279283523682029474737876951210719254893463278847946732988402840768890814617940626560730970524961986794892578558047825915834354140291239854933419047502586418670634811698618798841475676131697064811249910712598364058815214934570776883605377228275107144296604946295276003962719014398111275849193128669838174964279429883614060358733153549537947850871594031173811257910329041302800948371241987078472269395790389361012370731182002986776835905455354676711957411512029505397536729433279830444915786398786835486460772456484917326625122504628427175910765258541979877534657612620824812148325804583595169765583512643629345332438117225913926991307027751142145489028226735416592816290686440301190542624795350737623362267739794857057319997019627802114958074283050271215831256021491732536431826844097984809651956310391264863848460261754964799999067487357262787712025884077855345998716463758734076151742553984298384746384682072155431573735422350721275148823300383527356280524763402914436685168248326744643324471322365595433715649362744672892044987106654823555086794796191332026010224356086996867166943401910597930226582389386874967840872495731169088919718809941202478883975128308097268157968015543807773035933314784201707145521620324555532133367092453825464293640907950929662306262323600533639435473937206185034588179971449099461474670118797680340574664004388862632293514139660718142561547630166566166138571620801245546278705538587336478517172192999612904778200587898350624017980527594727228039402267242567160316085407170909617324763508676419670864755302796762569352098589633507768143872984135459596853844372327830268822864295758980942282773667719456835430950683989425256859003527608216912210043432914724046107964447090578081909218463299862901647540157673388260049447725605556495282545453267343672512574919076254724638689134888866045905678605224866059871790909734785983401249714778195817030940820663091985146588780041768213512486602692226211226717537045138425992766048113536930537141379509408622602798663297616751248345601450133557517946084653641129023821486630201680699016486030958535018863222237778788676135266688953324158727105719276847789822569930830213611932016533935557845152909391607412784652888710697396235017675725892929735509228245887853067697374561515810270079920110540621733376718993825109575918358592953894369157696774376874260359060627501399787091817809861720370000738543981000319807875543272972259040195804540490683830456380327866723101451441472308949154585624940429030776673100272095414222241965673758445948379903372154677892409993116857317211188635250274818207515682239616542853001452436816989287354023540666773294204343648664930430270239469107380858756679516183946184685878457205864633603068820320164734034705227963192482749174122996693252082301781654694621856444089342487341379947262248920376542256628373989844338195193211704218869882472152579427959483433283709756966458431189653844785078673565205724547837804344187492044213784885781912865661702749510043216655211122675008009708700181766306817265251148476425946670850272005642773897314913619453148271241260480809661102468843450255875563492268283329146686921466218918616241318733789038171056150712932172932348040736890953426363600519902536374436573120145454994818170042079585065108678585102769583888556437287442605866040991880037452213928435186883)
          else
            if y<43 then
              (103359579846483269363667437178952427684131141636670072825861310482950095920677492608223213002879647628056082061990785457247587808968367584070832538372251012544084645232947533823718712055929656722772458812744395336623288352423116023078667699737951577836392751462321087024905086193284224883397145890559345765464666906227711187754152487370319105997468489127009305927668347377226576886668974479775764840448, 458115942943954829038144939808895475048615143395934119148688566794083171879129822728210751573041589276982636842311863602809375262316439559093401362228727535187162514522872253062333178524742679428876791893853337617533766601590945042788455899667500685801898414967617961668954066527351938947559835914817713120137564770494511778635739784462542519519293493300954533251445967870361700820800928752755645541026764507715856148804420276657823239453148515198672283256898339777081419916967370274363975589958715275134462839977078571101591490351000450136073339153407502212363577807056360062014332891327570852831630143114077693025543643318724212159376932844722299586149167128857622411450618722354572334730782784944956793447770348229713818246268623054957761459307457403028753156281591236499249497919175793413654998503234310833228384364105303852660069923412709856781077270968011309721299826122132180624050715255823221928745462804223855539350276429670195036339506721565089037745126215280825384826822783177800767676439017833253416728485858859980704393715502679715566088470182608476972558221986156939403637098573960077858081137284309542375451705798671600669680659327398582469000140246119784984717324482857691082091405296085286407088551916253448395287998131850733997851734245673718766422495990294838258460430088451184458562996331538752602058916868723592912143986617053428512360322958255265439907790627163710038276043540510851235648536583651456361073305042734307101000766918629792505492292250070299395993089711058317400566822598971498766188272908217128589916904940910092563535534083726509363070288973440441929181895622121241253109403721461890518306906457735482755189822346221147993377988972752172155201036551956973114157366543199309448557458776332651155269175943610562728872204298611612054633987563182397491524692338009297592210460280138224068889791392476714616827525364929748217759916637008169987357627401000478341834785852493645126208886612667353915508525913849529328642281162435735093789192904615112325218155682088436084826607647701984977673831678070703095769678283401694963955168301515586939773636596338340012129102201009584448125435865443353551951633968365645581367771516959170747801381934187630608047000301417404340301440869026139391792302248677949556730481701915869264115707107258674286078764072809709436671643514351228267073043394814998011171173652936203910447813936109558578237007211036024712159758329526314092173202292325466784307941181025526235576012917269433038996995781267192156237934188679392749014142663302859720106826393525772714031461607400833230784609898773042789151989647096047554935680781251781783407426007320225887435614668079702208101860318944553596253356208779893354124562563559605538989878698750608884253836456253477352062725384031121183961476421771329868246910518162272499145023477017078474488006367250127683651600022101378688289912284091867738038524154420311912873168061152238998967703606103984995228632502472624203401043630680703162848130862528596581573981041564180298438756751031667722790199981171579843884555306317733340232170012853058446896889118704964959193843287476995286613568895567699664546114863269269499122543117989605268109142430787930527242333217829712898819433652350367797300409694018004859673522761475861100188245857041802210598378441099250853012929686293049112112352476697914259092618164774058640670157206586115441065376022917721511750036323371986928036445542739942184308649256086212440852780443775162939955548778054764878177696797912539433557637035863962547231610816988980424643562753986585479060545341989765832950519562873039972173719525387961152348800019043658759355906824370011388456476092095854598403541043679996743898578872588297159744445237033748408375648859472492459204693922219271924210577255336706413965192703186072605678074588284525069648275221554779208380032281659480642534704763871144780421465067053532512899162755985424477159250200448639656157378574906739218836358121755391596981535844903155928614911426322047379558729224012067566963457718911766992358970784964036728395863005674091838124457864796717891637172468889947811099325847555936587119231160170832436081606832697148178579587765804747227081796937223795492544898252450328482198866952287662719438166564635547628184813845208431547453237217965962921979089741686387266286749285607560136219601279668841831708157715037292723665834593823221111082231111324522277650429555788242504342956099202897836076275931443114701501528273448727891741646402248656439137089733606251349633614887673296327448043441147210390226784280362847200146865114822158822568470994910047790666707980279362438011350342068726740155069945247731376145505258716094511234022939511198336305827173614590676896545681723589219185626733796236606970110457491013264565153080580146470875081746496307114840987877141145343024124437159400795827278576639204622180512551743937824800441693854810607175459291546162696330264475044015550799547397577457767791794345241646500147418402606274379794729330962972243002679283749065012041457683135024418349026540299464129521362024230188681856244933900071739803473384172017531579269991680030636487404828262117861617408554158858290842498658771126318864358879341435986810783320346817845798633235323794046462128076099447907787788842621095922029169380265764218670447143107330119260666945576743816202841726907820648024729188764338113778210602614107091806056254023609939074656618346789773165041686382266170806939446487712177676997764924571111314481250765022037906108942730689540987518026924419075734562688869221610365928336546784233722083850791803639794047930129598)
            else
              if y<44 then
                (12744581620114627211832900140265497674318533716655167649251578795075250672161863180357329667638963498455990114421543276942805678940217800831187624179029211472581269574116544136728109356333168918695676082687891790128709724939775423540222594939635107504583639016980442456977486710932588716595574465808484005592905809748602196064307596506084484085143978613574531237167821919043292693003501568, 85147828574852996642354563092353360533527682257456800831210408876977885928764240379810928537420006718046520803378191684497183410548383327387696601138773104674784120031055408598644166622631429605524057598868295191694428797649440624415027380321387837434097822648993233586739839603504093624930491847411666748185213816665162484210145477135611569120406532833433198342606488575620673052004045985635242189300646640034797590590139208432347135652059180916419608474920116266438612102416286067138793683335238849727811355016518584741189687048357095129749932369739416084236257421791141519466818052951773494761018092990358884172487891059928956805387323658833288724626879079007631798271363649002033681540526757068872063735957030591696056224890711281966188893405033687093424339966081447322589966087164237586767243978538028819013838231261784418508162879837500130742355127367431996452671004167311217742668654132521856343998636321256873569393242874312367399722257294395533008416785236595329837840510229798991458825118009262077256979872518841111674075187772169620565601472993247954488238903351858339490601914609688059668789132507210639486181545218342501979869424693063244703078328598342480428821780398102571010185230946382279703465847409330980170585058446749993504765802981470610138264902050792046944215572307508439037526253388757958634967340036525899773510395389427949331583317965991863617375838553259742662287015046219234636160750794384873426537163435260932199051234526929816648193101919587546031230418111200789940776619605294363325923338949027133546250381510022757068672091736002029976621509920623503510736673149341240102504671020816129193509433523559792709849870310833046521093572101392597835189991588455245332265653098982106459512731056612859835448189126995629306686938384822096388694694584818468255453383079439600132969269443165793255162127860132693912377374232177522948766412554274596387053489221417297529205764755760608083054962184197367908418822229231379835718434230497931893114098665509977705738467486066808572053319766608861247613098873714031916617124647836941093763385001231817339801620890358547533064200967211891859809404532762251601646388072277100296925400943155355599026403863116964819579387393217830780983033922925300456294624694736597285977512790691859831729922708015119213342019509325472066177804629215824089565132462680914064395089550406950580248106969828708781468318308138434381054730159460072188446617915033878295937238591648005942991371540616218762033759847643441137898892775961945024070344229707727884755538241263577771937642356209566422730305117428612403429333947916374078107906157462585777237594308851817525344449607176507717396005480532630300893960931318496915621107503046720151387973833593559386655218619759007041871382967839692580628625465826615250892946834695911937713098910080402697428879435011112137314591660188131487631803764249844524085597253907012429122970780310432702409108661557391147351134374694938267134663544505217766295907038882167828390445591945908949170221625888316137707234424419425492419198935031808514254878149703161759938687891887043832421425554483289026193147142842127435355491189754103664025520769463721775210845213369936774329413856011628187222136935662574820642695252491071946594131990092426664631184270270725426738889462128194263185396743726408124085250704336779854447152577150683197413637685545802157257475501374137501137955703121431321802468760915788384100821404891725951515046536213823666879849919036940622468676147801589702934763488750572625622651529098477031979091950090226551177701594182452200618673333857063383349383739304457007440540930937872373694989850932114503915801045655142923593849615184424110768804891365434218354499480169483668001501097663439846714833591870559575802764571193337354381785229701167180705941351070961160076971256826135270442616248335194745225944515189873140898990304721852441787135200498073163172830449644818193760667047165161416751523561467344025330134237224998296620040021789960905687272527294457045013764957740180598335673409666248790014816419261378045425890677494062654234817216914753014234086441832436378701176150529692532310318683221345112725289490303383217104454640860503040507613444779469618867493037038050582869829679758727868242463913911549301064790064753649122176804088115867029642705818787966359022355727652264969109253058278535794820193843634932015407702348058712170902652791696455640513207116417758489387085124746184648334746079313667396677381730863375346414267011845723445527246085548318902522906578985142016206429640480057949038931818863354626654315759984127936239445437838996738167511884015639430750077306772574768717984225792157388727211974076914710673519770327186116434691780661968204410830101456975500023919018555618550573126424348663650322484280516180525691319168897764174630977763703858594412212553946875548130502438801439299498304171988114897960522297747508453045723483655607848949902917125627070525587536297775350799887293190524184034524140790159022033214610887015003587128910814343732925425545298412386824051339510994987812953863910255917857217020160962777936415677752960241428289066126826401518435143537111693015810884213451614555861530977446252817694942937)
              else
                (1486754982997462488967452148172740319451811684969660202059835513122017619678998067303756352202005805854986754636923514602832017722571630914712723441005092238569827286810612623557652583584702026358126588779942812075072055903347180505584359265388893168590982046125292631988220426149387707261285652148838856931779969722582468046055741835670763577044157954858206840121312389890048, 34414755718311082338353628011428475873806203035233548535932961079876324073935354977779917086600462092847477039408187052345132378639227214186294637081638659930002428876064832191864045410578556409846996128740336027731201014433741625328761812385367236247468956161709296504557388783995248131485496789325638930017129438341374054908041185677330717188431795274011486600263148995672759604265922074259210528997585886021839581869910402223177788812568986002064606633502713058272741637436257266299680949364069628857317435060035588700665256844032843297949789740139714625114834946042725585111798713094907748330129281232719588302341832775764323700148014805085961469756815618461968808443598922065368872084524729506707720496731564559150384095906662069221181441965260720232209836043342102002200308100655673703805126553014693860646663830125191991129768434814669107751773078768186371341028733312462660818634178279431472736563041840622034182242517972913240050293141330128892833246551515574132168491397182621234992903338738671667629333334050600238678878580070111080540525104266045435716265997976125628734786585717140355653730981344217712671095844975887398683913399047862423634029873614779949426984722854049737205753837451244837252846523120617209955995073300239350903732465992828516584700648067741785548016363205017927070062166342676476213121454940084155008438699246294490982792439625705264632955780429790791065875058687690066476807381028145161592443139134754703971337898197996763302239029448812116547964274140798680278753590848392168824226400739169079318467381249610022915919261152777250118387217443712267503679217406778071072034809941314399097322864191824063657296358502671604743159347092559320083103330402522510115329127267350300706979667323298467950614824138441074724132693768596375338131557888015079056513959680666315410136530866536564638726785349497635378825156283431475545383271619064147011830512681619074187896298054980627608177889255507200443125328877059280414554985272497712820194517799160240719664012654176283836599047530368718971823438502205678434014965068964908456031963226428159537348996080892204440113272652042425015454938690105048147345397352116640149244015244592066742439258562278522320378059620745251720285273793825553434906532595226367725659363460480998522446525573161545719329093017038116740833999065536429430870162525069466391720076782102946780202575662763248734554725228221008103303378700443420551989545895501941873879765312224049910153391314330544273139404053078609903240677569170946496182779476044503342298423965831999314874532333413352156762201965515105590805061735380163551184367522929083971221392564452666466306666765778334898916810619408666057894110817729532494353866918066360851945088709700823584338014915034080218846386646249865138531299532726109288175671733704776758475131113771588794670808178647737763141961376327772032654693982130239103784271124520406317787940083228174656011521750998702023492324805751051550239424965193446487750550424568021335773512558810071921276191582795627151907573312753309664756657043762028307979278143896225025131121006570572119441361075484881667960685185113694331564672950567956926649035242515373684768593777475076798614167858520110571786140997181694510122753456084148718460691915925226868331773524848220641086148956422986706325411941877394504536632007115295653983472490563480796881081443918415368470065746264024785580780697387327152121808908941597555506402409543572524435317123827939447976993251658899420755991391048895647328721761587612139558586454395535276927223845015965885207356187719293359307463679177337420985727354456537823062080748995539456211678821193962039196886051770532537046847405027119894993256903452461798035497816637758693273227010808085511938191288202421581928103846732545393275723973903347972673914886485435206592321452162274541856408833693362993052324471018502130741901406381168150643142593517894844779928867437935955674751260026040014754793465000149102544975492085445411295699846412202031851135212701230675380997044062990768785531213213685549954415258844051483121054467737292377955244412260980578219449450793407213585912656555641514178176182454327274902695991355637716358940914603572516059025917471579897157208673214187149803485284159390999661366800314575325979773705611618008790376242167473610273616936262987782915813975631089983543117187125156382543645904544721596026027686573128355045840691324661241422677006297634992465846099326092295683004838928722379495894560422875463363716979540518422912184561565232444684713448161993549376141502612630414301919428854941727274513923714237336410154447638091593083062900912291970942366847173010253339976799408525604964877130217780612305208824345489962557877896976971775078704066681406273782365075751409462360293390701856644752556463507382218040204064263570025804814802295946741859722326072167475517490853410548725144972479862037686300470957966713330679688907916976444808624981430944760937238609611046226006366142131863183671475151131865702341075246976482453010876102556505588858769105668938681161863704140828217313134827)
      else
        if y<49 then
          if y<47 then
            if y<46 then
              (156110612851141659420924605260506978919233191037823709642103038530534529203012803453798266482640815229070796883203907262255646276081643355175562244753273563408464600228569961740712275040099658580742020238935257688685009644607712157953574834855626224900326193222468699753223858945051354345716493848020422579966438840451772130423575542835710552881442867367254556672, 176795918509096620279320918068060275976268474217553027119256909888268912638901582284074981396645632135971133803152928010321569539797175997981363174715730929241657839225729093622198964959837873144609154525544063010327796146153181653161737576174720032163783276208454864044201086792680463387752725122589530631146931648015184743428197900937165711024799181737507406401727813680296621612585381871704695898443371322550040000887134493500544671953604683979190307627455482244693669128902902744091189587007465266225222740894784551661831689245230939705968096752503957317891916150404580998349831758496699726925155487116469958913444485790943692204403055848216220917122453915066510988321416048509526383562043285474189850126138572244298379063187197260444671020018632365488935250756663682220299450196513322381054478107142355570480879598922794279051292288895518982628639396727372822561062026839870968567742967933389303202529152084103810329898170379584146757715778099392772188229840047756763083311219702492696718742436824336228704354825799921771660678624304593666740212339136916843078135831600119352914321523130276488153691076358095951124960667175598531260329503328518867924002666171965602592560170711173040053900037992672911532057148419646111783088320535567405835444886974371081182230546623117645309380032988067200790806324738811304018210894328250443003145178698603499596433698234294233671588115390692458426700429110570501085257576213157942055808136154275470473456319629458800587831630890000916230168828971004476769188199552918482847574463126151025574914036750712946604600742351114281189907620058334052605435666944875664960860793590800810778161772188594701189080954009468417136326817225688732166785405450111263075837918806310400454645352711048877014846405311231822948087994217009365236746365022047590257582155581229769348354939137823458497818889916193225422876025963106381765085809909680511497269139395259937277845943407866846853630841362933238413740479038932436595607513410087763257411822841277636980957296859421480866393665540178690359024980012823200504144032034884716998563221160261669242445728436387777989652192338219672523284064660799738413085433521355484818473299105807638433801665249716057721361925296172226855844342627518053152193470947494514230477555802533538786948284155243251071999368397147207111147830059948107973673664909414321787250623911517737267964263255358064966668751531779516556569347164934581011846500984702575404137325198610804774873980395796331385607935220902166055914535581373021466937171492457425395062889529850341590436812997242283927101396413707214645265492665473663262239140295659064561491869942644737993573196511906614989705509243767039081795652570582447849474037344279919086832696109378883595130258355540080492123828163354298723080202637106318925941679828394061019052485461335038336271896838162854761920602462662111536168984650186041667571083532709791376758883555895838567151687691310248325827034044619035846816052183038038421196503020576799788808529561902968536982335885741103042846912318264659762776228356531943933642816929815471102874812045967845433864424994799097472113053776928677439067896560922872628341070333595287079091734592249595125573685268789950880861988913404738213983876956934187556282224287434864317415103092122018144721175418085268850945698322095282118167063348142124574976420563469256033840484135837739874272681669664255981374264790883183953412693581427707700112682703570699336280547283305715677336783871750796153817706019938938155334098995396578124011936486728622589006388538065157125306657023416360423891668966008783941877108089769286854320252667484199268155286099641447444411823414551682806210357223182184985093438970267009649769977267028208279621816464493910600520088327391662376980979023306247153394392548018687133958060138237656129531485968119487306963979473889440424505210105767747304843077838840705299709890617256278134022018478058465693213041083105815258735441739079911061061752675332728584854104982988295639998302048057400012997187669318633642326152271766536672749313386126448635844139501362653861023892674359705066732112600466061719606078451787861206922495379671195572439383523820332126114514952011019224892507091162754188016414307033911456369878685707968029371627919062409816504543840319992260077125396687838421408898605945485319059119059555617552849863862510690871952802183699575530987982218037373486139746842925990768895307544371962994322643273962717136428583779192293931807816021261120642271274301753763669824424491548762587065699589391392054155674923969737288208504684207889099120669610344272481488917997817868783146647967894529752538409526532912299842774370222318727496656556365477)
            else
              (17747722841408306475795424290735622966949086468024389828035704347881696993882797394558392985105000088746984500560712986634226898280549182189265741354024335976219622012272366164550848709379602806662649059727631049872990679337562904817632514034611270524712133894747256130199261113999015130560036060928207436633061543716233120115215847106064951323000832, 3135415993300418771411531584304076635635314033061243114508942769676840737119719574982483875928473423333746485789355784223645932554270912270027038833903868480721402503357382048764027537030998413631555369201025351563278170436616467277874016294037887512682348549660724050271620907474480007505080293330306476787056904176476004834348554293003377204367883921479405926256378951136414909826468823011986526785101578786872544171826668364822165107376325557135925911828716041653039771512052190733365203199294135486910580194364208593055456875653174781896209091874847701653167304219448786600211007353746905683078036823626625723583571869835690522683702551297390925599020339465181319647770390880844956503157523551237561501628997184100403258476034214219062802102913288196114293655530696085757135310484733915471732001480046136617137560950176365536569266703153068474704171238293331270657235807667964542147989965269407575273814696244345619308105791108592982408911490452221045619023962726636224809501484516894313928324060513374356128295476831985902842825557875980884557789432031777156959213672887306560916965326201221349911881376462594721782525150621434537154895140348197890499999915529677900216352996875741603304008130708667385453784040275601093440642003867262330125353668441900961607035640131001164441725124730574550609094428946545873159299394688205482838820001283181403973833096195483254135919266359053682101430102884598927985388945386482172666737850754826991400631918490604594898016900422574130756918459291077349200656233775484246521144714655385693931013464858882832587003315063012318515196533619120656095631380889506496480060597479733059454235365914497173461380504244473827457434024327128328915508242561040799703291344661834401112026366759170545418581434414873096878274082173641545424064453618572283204221136026668162053038343280275302991163675665451427859965435854690677197708970572995377495447522423715643436520945115510300638569756984247594392888472469656248454384597416579450170238048014281484272029026626001167015386540769361529840324361282195699457673391728319809353393381378405074440327838434816556730295642411488385921519372906789974321620564533241168927906239693473692222011910106084006425344929168797056959584685778981788593858275634718827632686587163014997674756115839820169778848997110198666440553284269194765104196712060104523566858137550916615344621463981090931693057428478778645356039046335076153199316831878662708147001868692649807993743209031116008061035622136276270822348282604686355060684173650396451852363481997326508579299849630252968096782266532616425141069373716403618792101680899699626656582296116638435380528180744923381617419228705107486339464036917178773372032461380773288889568239730998030632848757213965403941163093455657970712505700758126114225024920894006739025926717697471899032483283111535189795808843117653697997129429307899811666032514906268538831935293248661036621784022575229245722731312771979812094890510117768117202307841546166596661038751177425286890817993063218370493066325729435503050533764434057604000030489455960954215756811970984843778739063103877958886891486235257448331721188788127782887737958751694597764804813994233637010609333532632362715047904586363052894360005962767000130018177409552569167808983172961311805802432490600438317055963467609377041918466294804850870001775851539854212585707930992009003358229919157508793331242654405041167149771175940150075498757243538014252005885447230477804256204754130110844208485445628808392564950016911980623932074491939255460164269235712736302120329630132452885795092956923387596664924925379144906983697997765790268261968115925454356254507363915357026102851460865541404227720762644367893795060420490488340215588099400232197432530102500301153815930658455039222199955324115980429247949211450420936138147599424097065665069038694955691835148835280611959868741019967633269193431591982605284356313929401815563544224359102888833654461624676597026185861707981936422506584978519122588742095745958661876339662160935209352078802132188252573175966841166627401046623273908921080448615884577798845805581111128469506478158538751073984337476189371854905041202896794854720871769358234479463768244438854342073416300224678600701132449534398671916673754786468429316445979846217034064305276529306903715387458428839021255157564557017461490563315058799828301565354022534645904408748973525941888179134116881227724784102847548959201765822637297480061190566040978962125660691960257487207908698922834416840052437159556791958982)
          else
            if y<48 then
              (1905541465742811670101851037569899891351453376672697363741023663284230386685816875300626614760450828282772772146211613391915752208563930325149005668677463841707871335091039396819006244332842264927787685056704754161341812944611697962147036712652148077542918468776691134239177413641221053948195986292951264485586437460519703880549843730432, 4236798373453415012692651752067142567611657668462277199128340548970989014318639587123420306496767804599203394129762161329168892142682172878151846271813255904069532410743208797189837781476573658783430505992308611492139825832177472931043388534911863406598899549037688814763080108499919928563199142211928798750226258218083075309814408677760894428037272863775964506459434081310047963185643274996570804732677287576078680344113056433263516137188100638426699427244501833754058077620903476012008746516408417789053818912597642700380441402775111309958830429628548141104822834705464847574458453423451700465899953720036590728321100763248656029548194877044511284538434577779966220828274399535448620123644362604858493041270311901850904759016159441156202168997533315928938921276075804649591417688110047049195747855921036207655046430939933281254763950539504812910103598845767475837070794468228367375804076933774174857389070090748447149233782322367840228129002158318215942743858313299984663865324683419913307710507404028382357840033290631595759060719866727098995000891996061374045645539420950895926613447777329441703323937392603742707641757394138330149015847162740765791086481055095725690794292589436318584991213517778855598981364693946445925462768412866551881141297849597293881057898339423291556214446613693735149233158796516593276194720167515070752830593846108568609440508262304116178703532934329301810843476365027006413885135888555075544146979050818412871254874588207667867281081328125741791469028497881752826956050221489979175658531747880497696101253375373993179314906688883341629116199402868151976561169678804870927824182512064533015213706522708673118218761198963850887440024255123855415038548762674676720644525958929938883039948809382924050956923549001056815157252218557440215249957165244228848717659819201551077454774186542406446172011525624016493174726071349882514411436792649328530244682543078864759168942857615523553375944551032979210561879992630213159649392938765073557083776449054642982851793362567984839675379510010866219406479753806309049060136625169811209626336731562244706252990041361625487992976153770629116382628958186409725446034009080941409368782227055226401229501428217162226458108784424083422153179762477504957706475854795838198782595171837759667729627166266903809898383847486468231070742997257272367624270583873679537072856394140691980840829133956290464322713672527294629267155213970396127212543239947283366099594513202510777902522024137438175901977525308707485226234017078439957986268516390084549039304292462123942577209216948612228722762460781404490779953798077675474018408271137508421069025147578552170923609232719574095546985771786114584778804090541149035524567124349942732578465845145180520860323269048914874977375117744923725097038128089566505745296042853470408663287469985232668964691906300585777850066831102882492785526480255180923082993884610312316493263859507030520137171171094083285034576592029505890987496903181218989163561766097939380134508823329805402355852641980251571565860432897538788612438813921759041395663154487770258985028290942985668822145757631047069413897969861451602864337487139661933971452646782889302051217112269809055429616543539204508827943262964399049060465083660323077369467745073479499382412383355808331458202228092630538704996139406845526384469570645757643266239271134051759882975515978133038864918662267852291722737542338010056633435456048834052238520180273886873886841661334175096684965366186839073443840757120574310555498613438558030671452001554624543173378247223416966922793906393349820041561245273523292416318956264967376486381260677548849721824862153274625104312584760530120446144382406145101120110687720748280863971294653794817742917996525835388790060169382579514263963273726395656145911076040863704406755488337710058929979429901576599212944412720314985316258610807838788403861211282220970174611322962787969012343572087933658889088684174629157259215921878544538560873161090922012059669563731509636943912637259310875428921460639853010756291892387898135550964016187852693923003534286190519464549654407634086667193209865023077354873900443295446953344535447658779637844526360297615037307297800777355312276500411693104645)
            else
              (235610194607800686531088613794908307904325538242686904780384261805903741824927202008678219626317907777355338955464272101043589814048859860165222667630058056712237448144639877815087255842088989055610366996935854597479005683984528657728326910004438184515511205794831125202420750855960464473519905233009338201737300566991306752, 6203117876458033925392235486294422527528958896350635645321483090590489971425972764952233070732904613528833013868965329228770221056205805734119621403006935812186637456427031367149986443044735136394151222597406505324878938734266692666628347002083099402698107908408119843404582326318363725269990537686482328746535424587320196939398340522655276336038643506013533007289379666182311341477412271913199445358599018263067915629631831761240386130453570475833058165568107605929211859474705093617277223683137603300871465002916275677200669282642492231559599662442596416116498096030210127669481813427556701455594079034258254953831366993966217511398336006594363141115883487506604340850105660155408606509577242063004916240655444948229721984532642780830143906222959593257472153539255586621510356759176460119288446946655985610437566560090072860259576931386524781591331773245668123092353411998059121631592484509001913361241669698715583823375102488468586502861757987484625386222968978715870518223738432954569373415442839462370453265010427876117650709185598311149788034672510325277994304217729575754638097873534256761062484781998679641986391164923021378114180645389952905505586765827732560524044464306383542789281685392635501516548900934094847223053658675052043630774113080314009657419255343455947356018388262239706673644890554231164663875035488260139755398703853126294433250138282229862244853818105900338236338487239050785683316487652598871306916159633224648998068689369179227361978897766136393371335229839378862432616581162266936770716128933916592914331019236075355979464987734978000375662802716141347280024196556087050217228678546901960950388485985672139293517297133031128605575477996034652017157890760104361247880100911099898916968941469558287418611947315022906203884300628831761491211350028299705121324402579914556121927878383900630062491954842150458038579510629938906087099659030890365204059652848565478324630028134045613178927957929993586859913367400587949418951238615217593684171554006546375973352972923323468912811445711614445775387481770535222215737501250643536363420044593917783359851391340865909683018354954551212188486423088491485005710109599055829080932226709256486811265217495321365194371317312197198168349860444725475618995958437909492333164914612554146009039509066790474432732761566718267878341564045189569739358116220113033654677795483447102424334830304242062297861054215484476229232829369487151481802375540849227992455673588895934289090672787636579170681615143437993010749810173523876980080664600633555823922493254217954347492571307462409763849183810460947199136611211850149014564284697553668339068561976912567689364685841058322824838478102129629546702017944484558616174010788530264625010513356278875255417064487021471553068841886420752872432255911036867061289909901567650801018885726468812738810371831519860658686031703636427752606532878648415557653066016389059103163001600236037787327592413720929627858434863793443753217165019035297318247985644832605719064169519916878361302892018124045417362686395665279162606733108941408198252362904028164964777927190505292793601453393120277168720729829900735454010009690357098552974011014890003557061560235728476264608264680265205940373528703687613032450827883847819587966119556895820246199484746688384106242736607216419160784568081019218777368136025006448486008120073083536384815376747196548100825459128315588892650785564831744924961104513672299530912172562821975751531741450668999931759303738323111557460991242232545788197841006190943066868916519832546637036606794829503506336815666107961260762395040759021787785906183794192352910235300212812355126982827539999718126463019949276959874790219319374472097268913116946802262110355063909238943945472401667163139421290060338923320473939354407238314928332784105589025925811064306374921422479516434456219312443822141287560033258889675538968675759797761326492614800110950477766708580576255794584774326194650508848464025030157484071147133378889292370059049284773796321099627728883684757246647548176985854)
        else
          if y<51 then
            if y<50 then
              (23909471681849641161375998447717268699969151260218602277317786331379889837772386083249753010939553841358318843727634161717237929797101552221646165068471681159130158453778937988974930448549319790618684806436799708821037091543733648612248831381543340972436744925862497115145839964275514535234353635210169719586816, 117577363511871193664727005173930690119708403027457747082247041750543798763634439885059602738140526962877167147109645108706740194693938876406905219841872888635015340224764234421477909740037236609508000298503485526890097285896519868257262393663829252073307863554142790726258091999148193352744154112817398164270203051477544430683968948910559512342316730094298248482906750392061366377067235503479387104586506689594385695686217796903331664201527230904582232387311659301165114654093292968294868997038142771789715896637090638761671396565601590191418984691929015497222889592318418389810494968740429898257650488582897097204707927046097762714099395921677843481358072720675366222627337702336533993165409289300022521213901437844023448748026946130592765853197789068357169714510985935296376300390641480086130885733380312298474822792991615923443070034364679101393753488483167264814403519383401929085749413776330161725111844047805217997921405372195305468980355633879037617788892762488801997499791956323853398183102878547119567202297793805446292532458336543281362977873781635833750733933686126901204842510683330353668782300277942174940392784973636249955616548877458769812433048268726809757167335164233753637750186546766732974290751508610767528268278385422316749304545601199284753640081557020464433115880146423830909927142312609424161526493945049368376029300540118479719559308396197556861298040409824106753493949462799609602979259005416885492044616252555129194657323405510110223132340570912710951296581349133527222313403503226163458915962824011651464549347687817903139232678183098571572528690244040281133278040907101276897545773212103623748602913638098199199601610911832112047268404916728075310124046295405307240074332453229511518657643735391449485011058401257716047852844624608093888035995484612843298528821212862470575881493640441039561139357004731020600400033822742003700119077905663937957576267709831621830664698360138349913709160611800579445596938455364765833407309487738149979624052506125418997225015859314960590016163508719761044323931602587667466405306341967291312463458857256651551644918540098685903660224304842374347453560931547378395354321455559245599725950343117662586234858125351175566913187437488863293199523095075897192012891443169694596072040546300082756236106325675366604885117272921585170356066375038706235681365996030351725536832989507485641429868292724142872923104554386515594333510547786721406105559792748548771111971832748471019013909390016881171636382286450601590524643238691235443058969132615301269708583011735153693431121632347614886480078175624848871465290622649166929685603243499495009815711434061900015196716191075147670235560689281994105661075448461294051497511615951934496083513454725335239768965740075896526487417527463134572177420946472468231653085453715041191656566596631402220899716249362759306771985463942417736369680572098073208647482132263136087376607437445305464193775695336172284171430911794496755786710437985373974601836700602683174610712703004147518907298044997929732857741399865526630951182735720705080101536943902486645816058521789652961959010613504524322468322046516225319811905758460260452289966953383062374490052230511863174932388079125385733540800709259996297146975052010881241337507543608262058012223235240277451426841093662400091563787299599122398686076222172502305175333426587580767744669883975455658708657451800514423529390965366216574849309936181413697714116081940288464738748636205669897024155465070035173149578344287714501011647189941995593539831476534356369353290464116437918566890508453041175630349685526285415623651746871583354731518839970008075182515495900283363400406549588575184744332740020040744869055670232694012076299137399844731)
            else
              (2798664586084629106395117598745520964835620745496557609654322550156268334966883654006732068495167550653231044821458931323563350054974912193787176719875494582515242548561682889541925689218057243364799841177727163944949146026832614663958400288762443386377266497081862702290133495017487894461338746880, 17368594251919535314304554595018928802172726520178642733243966187265085281976005077592606131892589164463336083021969130953977525087343017118899992817311095193263809958248391117939735460708819288850824864613378279095873976739722068955592769186291886321522306601249700753998083443294630687857789225845424724930682293545262295962150964599325341183315747473918303623087745357261008203525576288046217588558338251154886731063809256607806352240893918813073799767516582442420290537430209140683962450640182335602947060022554752393149769330700118130235413220390458119363929298210993227114304318878862242582918664960999938544470674139019477169158397695166042211024192074311672383365787085052840508347794540829261450758209745172468372182733951586296037443811349194664889537882230231427504552864796021231301922501989870010765996288584355060476602627730093094161283983961609247269228967267545167925879480750517055273828948439657851490227264071220599552257984518072258836720474546831632770003008787950689324357043254147104860485435019347121952070143864195907480169634484574878429386776947959498602470609288584763406918665410066837984154618979338342086397653229564598915865040708762856326031615161641962433367753444634006676235588135466053316700237119338511425929662515323838193801405012535644594741841492348581301208895866063621386317711954186839524927449874671508337397525029690815563810377378105231806258029639848978140521790405714565825325737781022898403129148073057475324850673581707430436428903896057598685364397788464834831767068704574100468466944059379490954111796182079460482191102018420904653035130197950003550992031376152778657061848987785434981408460914468925440255440545137700488043563051996941053845104454810849301927587738684950271731358670484604036716801851921143587026806203385625172203681091320515385157284574746333339572910977722367980212984026614926526706001692865641681768820477827628513413965010582866453987398355894722672118150910411209494424188060245700354397060422501066144392406171616792900403836019899661689242932157762316528459685592081163116785269571105097899513078121028830780740396098091685059629293980331204537755019716312602848809836763811851003990968880994843376937693705694971913704320004106573285577024588353945684035889891861996314268948894031540726851687040196511500704390575630105154014183978808683729234549273028763279912342749498673712769336879736439965348429140222638719375438455015617779492744502919569388275483639757164195814352691126005894846856728665373688512316982046267254996473019681633804905753776587338187752087357718764296492906206556457584879804630246236453222943493248228014652016064837113557410353485373173293756125720171222443252176843627689200159470881661261012461542702154518828095470039675292668752780360600506985692750964995064562401866257938324906616195378709339806862129445498816175163988264181106695995963218042149885473754292274602842116697142516194300227404462066500648094786645624176948579798048437554251805183899177956253479515369060647689516380707754787479099734621952376899339233134526405004424232956868622778837200360835232805326052438448943491768059634684442761233792124281611201789402815601688156581311069813330961347086901383656758137164480891741867743874415743761646718911785562912576877880959367091899252212262002221580311111812837503287686205563414147105919556292695853310999405758289175191970299019566893586297073975576381440718235075859982518896850959662950771427734989302429393262851007053147162327401584378169162791225249458658244036223537507683091498125276537052475018638453903)
          else
            if y<52 then
              (308877497482741971017469969959932325032710107302053981618044481346351816609662363496395444744057608062739187230601505132879485338391851238104266079354661436511549234382473626640786501078959692029572153608471284600489736836720149485160449640611242956433983522324389502573472227736551424, 113079477584938569192845522461704885645496330641496799492834208569268943235154618765663683128871187789997773608692863836596188319572024353290664263744373635606106686839613682049846364610462759189368628803890089790910731428755913169470701394571555750560286306009434809925404504081873159158314144889319670229028004529323619994218045054291832978722276210960502353700156814365870411719261880743600626441466139571332844039215999528134226230743905119754684563763629202006988958951250456438637363326873170143506814165432964972469167384369348792623109416771692682806288750974614492230867809966723154245714885779986404304740528630900547468612655603280057131607265027015318809787073983707415647593024013437315116228178223377220819324011122793032608016563139445458707119079185313517973725755275339940217900512033826592305215903867725203732080123088482799007396065612623751770617662348718973440942962120166944878627064533683523173638867356198777536352521364521509426460085164997484245583757930364773792274878209626849521322420797109860614125953990308595487163095898241103707572645610100494462466463857719097148132056362601012935162735229154698431206320379680307190199726169871607478040288673001839967403767328810961250021152138176282972377668907009452314436942032128839524668484730822481903221711794366276064456354672726270352216473018374731777056581254917091084493878649426139194073878773606944483957157510274679863765288084051553764103210570602744504599584469761727561636763381173055114877147265641212553732638760592084970466973077166809232867219129001692130008586439705080638032993624403978403337904188795754723083955891276264416327268547246691616666516362595785553066424367308258645926868597563686835708967228836031674758801169854103569092063050347525172782223665996009615367443753126028708265179247066671868394436362011123600606809505421063105776890999799239034755050938921590405233021886812282419439069461835026044960784206180892675851216973055690396717867928961203997703995674927235898972572647672625968605635738179957955209830182113441898962533229205399143428219517302054058287737749628047337766842597274005616745229642203679416000227879963413074292593436578411250050560724780775366977767047273040618269164209045593425970210101705844720232695225933991467071879129906254278856103201203634230044379862913683494922762085757404006333192286168846514466838270026757363041456644789707950066416303287068413949261046889583074557606673598454325214105255167375334091967393117786111877410938005176694871151142890837778063922137730942098816248331842174891802882252031216268727896292458213674946496252741598746359852696131395687802629695672022618277497516137950339523213443875612665681554699509204893200814638316138078242169042447164354026821970375702346464276719976008213102709482207194688502847813209367288003168740730248905484636098674706077437929072077460866088788661184801272577808606659384570700319123936539088681256090837640797989251123988053854443027547124417528819863086965811740173201905323286606360131244608585585928134236353164942597449503514703236220520841294217526799390469279323578442377011398910654367204078214918133600355661225441444418132247895239312930898718726690076604120214662672628151577574923810213672793681317616339702353518609818090084759158449180)
            else
              if y<53 then
                (35115307943803469249828268075604395767199458822989076844978257143746656720126692945794454508850812170802049465151959700192538756220057818786360068927878624517620006236454663316823827064250415160229935891208618612308171951611060451547840302372144530757784624662557137043456, 1355717033944574099502705216906966563971269184780204187023642703875404390981025719555992666066094577718936447256069995399704014650064155766004184852668800815371347498627479042242149920013971110588804957361255412944889614985278320218678361207763622457125393446463230063273632518277434183208846200183517268074573956018187433324335248178305526148757153342790203559351050870276311348418052253324386674406088365023785525205568118198925813285549698854200352642852182824482867762600912068214171759520294147299963200191624968875248738536228959005693526616259966805335608814871247111032687395879478691896482755198279287371035686324217577585952632177191987444268719814862799740015113879521084122459445848375864308866074368677509360651081296008482099840592019930701492451384707595117081267955753305093976588044113004840832038583907055493975306542581944357146171902766344438266921032565544117138563751742247140742367941000518839067378424110164746705432962152625589706839366961868116781643078940106970624763435422100619630318510905506223589821668357737990359542873273580577040626697637574881918348968263364811366499091061598184748693583684799630932386182678061754637081277208682930875722204226261570560075825033013807336021263243630055348135819377847602144721277483880508633840398512242622275068478025043839744164959166282542366692760536578310701451201701457407838213518594909543259783799344381293563093944177634667791707245769337617659071294281326745786642733042707134107620267851017078476073837278180385793805784082954650079375296473224152825273153931889497510761753923123584272790565183813629601341101869206890977416771375365092351714632404057437677701530811995923157585560222198602483162817647285672124357954084189582872142651299666971679342133430641497038158035219010882147532529537142085576057592151894153646447280544861753035728072820486817660389815528749384687959739582004519212328064630302172850320067023543312517237722597747546323957421969681070257378450592863256168504209968987989635071003727217548540192303208414411258300864996888578990013491232150322202029233218744721698838035466912725931457346739958518265010265606546143184312890862897720265521763917323956039693157945122531723407291283546689051339563503609480153981354432192335229001786813998284946619609337435065949884936951033121045660745885188070906224413601031461721785321407825709548367794496762064313672561618217010925287233117137750303091595323956951512754963589925755136938815777549049207680936553433930482262269991837303475717726772298553141748850836549644607449380611377422551691314354709130938118906929787973484468632295717530573859606010192834700609653065422937318704425256062783431097072646335549418743736989834153734873769121374728519791256077174803096126974942125234519183958721621138279050202289820931691206441221014465191446492968842084482435837331309264743479974434323204895161337833288081109719847447704593591339621042529301048316546610708446452445562113750119398835853764395793860184204920630356474165580610398398747806988462243672225863752428082161282116162230007441247159951933379974434591570354655694934929548836779640358083353119110693)
              else
                (3870151280953946487732150537357392277188587649231375246265214200828578493762191708879891214914803164870559967439489875177277821916324491213485174624575239828929115368683915643028506441636660124024799260145151495234176025514510565499294881684103123054912602112, 104465027894107082623182174818932830315100398402869121210489579367604319432635695003870317004050189046062750628478810548729904760076871580821585407074512534148810386030432256871918920043390225200459607172102169840240960727795514556700483075377794275524667610010628416605759365697218743555308180729186382521526264088396062148915731401874679682514871932816283181988121647839812651330104830313486980073058397656850848462718441621697653429528836809546909478306579022446491034004931913774206718573844136264753151905102108324036260239800838886726533511113369790955666619610352715748501394163994277364039504420416502429893758685212493361870558819102155272260602180354362311824550897704704214714794680386300081494873532371937414934276056172346657900887282880937829769719934247248861820814802038276934728411020832708275655101378201337507982996612493783815623302432448054204277091337286754361939082631700590935269183606031562924920413505305297054003476033970849090129791769721151145620250413045886181429530413472350271167626236073608309370767461923744057485609658496058361097865769494133683879919438582597397679867488274680139180654554388712305658734647475947233777777998894472551295637047344631003229520553889288546197938263231842256221574620271778380459999967286290533126694776564849007362322525327959218406531591357939990006482121856514021649780231146074082678539888206897137258461358607067594523007564377836343241273806323882547815150906961303561478319883459551552267133930523998508615858849870423301508512629976152937540442671767343132052257514132810816810995045521839101752159391275922385192774221925039359774116911769981108240018059577895053390948094664484219793927939265189012862128774151127392039035062459163035831250020510805738967465793418340629377009615508841912788836221062672184747050941927108647693196445737128896686885905873776631014178894344028492021942828596791419819212734245547624270354735926688687891832902566683358469879845958688576120201581638930842960588171161761803265559506592954311818731960173320651605975121136159255548052132327231645728932211497015603825293278452036342579241606185797417452172542699808762849098161383478300341732925981748174921591346900195597831917284092455329873884002697494622894145541161478711913478644720785993684923151085369324297200436058115955199859475323344101807928731731564787178009658951857663739200419546786064770323088076893308842193435644530496803154840841797540337440508349420420842236290471894287158479729094192941135401930816678381631443181389692665660509507264579456264953982072302967748291651479652002587365826569456305302388455087062526007937470644598470197808513608433840046023787728131534175483290811850184276630136627467457732789246049226266761624593714765903048156000415611441854414132927230349393742013512645136412462823685421024911445091241434089)
    else
      if y<63 then
        if y<58 then
          if y<56 then
            if y<55 then
              (453641341131141045960861154176741638891540439973800310227376008503641242411937219070333518751492521964879158431198320700314697390647885977804085089872740233040933170492136439940833088442436033444112839049106003149845744498148077144793678059536384, 4128000380507376296915941245247280245788879592872450014338106572940569198052115755303959865299419787807213929124782887136851010307180962387223039364905984015838575338494853860712754329475474540114798917207468579954827783491490491861848036488320848868871646997175110112345925798251623382266649167176284523814961724697260911997541813297731259186741726766702331015903877194774814149768904226233879544413700276374547419623515114641918885897886732463822134290826264220280233972109627961108342520931165764505564077393629851080976459272289931882388922500785890693334019512240792425198672283018246471917049147226149266398074278508182260989031036590999597869899390458683215419842532511822487749760925242205326503975184871809681385253479524682864715804917877497470280492729211642037203499614245744809469919307352912625830869959762974319094701162400720098390873498359931137680612935349198656547180027895160493424152585687575049928177504973884775903281205640740030271449455891305606850593234131858414338533497426726077219892673383007545635358506621306789113814448705635699550457112214333186136429251839956384971727845989376518488515766969484471884188162469599943239757949432731612927005595665595338989557718723987592314474647615805761727645361347735729520374742351153472061583121626228935990782787004102958243930152055800973276353165172088179993102895834303843293679624388568898922712425138835460934071296769608622131351485263341240656649977085345056628685288332981441865016316983403650540240400361930435055550770467883654460652622973087177429970754300667059000907304182169307964158787013264765325202258364250648223157258254764261179756295010301924573295646197558332965352479300945384180317163388240698018285501638555368226727941084461899042656789530585340188203626449148082982028121824148235682740277294073223259301682789821886389308107047969086910168207761823631413104414818092049644530406664683873149323282398311112475787131586211737182512749517035658669211568403858029535896571093880398297026098479991011576783780934606094848910302197575808564720132395595759626112190783427713671205246868910207913634304062496332564165641264589556171187016429016510710771546806532265555624066526140871199551531102445339371636474438929499574390890761810402629026891277187267567919224676129919636477443300738996000741542375220165321753867551912895790910794332229527466613176258439721487595026600952811650224758989380793344037374923037083010049747860510214716579038508931913573044890021887535287694597851243850234430209770253317528111478127517079531815335866693486388164560996406372935913495734572336315247232689357995920012279263403136568696729313461061313628807294576925933948489722451203323647388070372623330576)
            else
              (46891246034435728338827600979872844382732204348336541853705741651639472701227890652442583355412261781230573757854735800915849021315185018724772106940674816366894745164099303596596724321582221140923191161193355943064552718231856349184, 10850830472668197802041419820752945731981354742539329824504208713091748379893210777915669152344798445595884718606620704534045719771961367227924157756081282577077943365375480997623394179667032162820580336023585247162920495875507824405945386432216763714091711458341913671601410565969893787910630580616998278718114981794118781830760020885241083244079691316935838875806916157180024868072855817297867162979719518117396159222989988868989448774974363118418415764158524728099090493802396770876576263650840534542662432298865399540627561493097480820151600825035622725225976378079691659769771837679455201242180127847490207502031323143316049387533479184617265061553822942402945079758240149815239960695798573856873159438059540127577016193062387161596940521754026305459459743992119626031663061780725814967072552089243710017282108044039856126363688009972125764394915046894926646619460952809602255849605918072476036636348784569938256533190336782544985221573751560918053361565616771416320128183607881434220863755739678819230024640682161152835193216699053269988790609816768321753869224226254080471457585578017698533410196466569115977768383141560624291628993190131204086863335408157468918043903240063110524938050930300661587876159371654352768626777970536231858996816768807185527535615159174253243511244538988002005754285012002461198416340188515818476235120563301504499245721234719712160563310002079035698920430747641333252668130312550528062932453559563866832207311999889007181653609914671049479603924694476683730450135175273439041899837389263155662324547688407758721202026069566372755453335738710813122717999906384962885366016069860549341131917744215992576108091717092696284136754271247997822121766933123356136986532939165144574385384580274079360782121313777359732389968337591534512119614058430804139872993153168268880469545968057962792554342145158440451030291617778699669246614173527484453303824400977592795801249050158089491254549138143716928466851549443852394627238046787836357219754155907664440805503726468824401288277573985292230686704848612903521787922506890333960411622916015785123352857865804974216071133835690171527161432955157812621571208936935174579841442290061298212394424133211420519445642680910965319221236313099482318306071304677005871267538958153073745652100344473240258149812983065556945567576980360947389512099737873203936835073208093585314368286196147638119194980827679960203278318302358284531902100025876816955750247736)
          else
            if y<57 then
              (4448412947521167841025228397150875636292952675192067747983964758206418100261384287455833295310919508752794316472472784423616325450688843478515415905162657866721299148354740639473460609013837092547591633228116650315874304, 247462680716096575734112836238242842795718641942587740691103725287191523942083653857062242975915918380136507575461968996868075907503498022186328879294484178849954330832449395781949116312284025856272304873630980756190336159242471419595065209051163311914607151082233030589277897135317106567583529271047672233651462387332340139193574900041564686106044101119359650362827243476551420860768405235279857337388696618635691580556841073580754810541816667228969481960367487197800931583195577133859478298206005653654304495364499115173246610486308716721637204938824811088987524475440141122765663309904013358195921090074927763504366993131986611312814435969446887546558939720705550609473561869067247410232801167283625198260597738880716748262609950517882442543243640440878730375124125803900191209394414930249349906132569405256373944483835996317910922820941530949613346023056379377310923881994090944913973344627376401092271979699249799418976495642277359705439137812860145690661127833929649934921356152354496279857449955801509904125057709011560799612573160764924920911991246689921192209536909350726993468126176327568909176921831314857313352568514577926147107964578235973636824003200823142762523786682846701549805137419645882832910767815069793005029359281975559232937377915454029803686299903166136751918337937445524521664809064218225464774388321210504522806211280093246419345596594558849191949714723030029115708160447505816912546582888239475543191099047134431810346260799786329543055282128566081197033735989840770343381077585365190548725200004572025298146193315744444528039612306381082977284504932945621537405839926004796098366219448501759417091262878241905824737352180974312073752637826148309146328080017591783498520354449261136090764942289267676894309325750979628041353195024356449390617778290357979225150278632222346386610871747840004348632002797834261638382017828577488313546328179042595748345933963314673591065690992556223871735098956410145228904987765500146125204745379620761208139069082396709549624540640679673621155132552413301649030184664589299525113714755265911346382161108852359653263982083726923316279322091369777181437014702985205135544775352617747026021724733810241734401734526836237169502514405944621138301484901139068956005965648322569292428406383428956761123068251084596777198267327448296953325)
            else
              (605741755518500043223351857767643466625268215448192839153667561640444022915142162665280723412333587175742392188015224018719746915651434083274581988644200312078548110424364582646826103911140518360236009324544, 251522331193043557477180487079539934908739249794168439689833700675974997915624996656738668210523238114772685128286712424104813827584343764258864197914682066642762830508577184418681694452859099141896817131147339574315273680289996577475233749478508295889474653404551519942503776565625114965880334696209963963879313903980001731029405483359260081532396333194828593736692621570439696854901261622012193264449529340457747438818593777465766410754376734237872760457441086187678106949728477260969256342683235523546393738028052410863631472984391002615341970861598980652426579269762423797888405799417887183492792907800758512114281086365567819993043439300024901528295855147939893894847965411722550501341169426959811550081683689058819526195244416045876360642273828349851900082972385621445667652423966294025907373605223764820068958793095235834242499311021456365900280944772086354612827488454018090146194099040808078058852775902282101755496729710446248905163128377082173620596681444305040121281474959048912138044874774219926688316282408687396281005118559416097448033552988764364034459943811535584700663656365748827317861843686757197954112692915246442449293449270846648082507227315330866265090904255007195786964925432042659918916416699934692203281848056093284413867536907212348112214064524073548818385834858059963825606200723857558844728404741267315315287927193040349630501397566192752464600944192716351576201254190027521044319516377680984177261696618469509103729881303183183941130005181045666392425397392778325808869955208074335048868938244994423162895986578093274906994438722887047040303199600603341250163493872194024946387698817602663678154710996061464507499655560289455778034058406512581705201263528693773301717134264200842223162215591958688994847654319481544859632150106053429752856007409613800361356794995827792849444356328637569463858148495913058610288417023635334856966400842623948323178139216521947635319332400816769804997742294107323134191915390955133492012617554509535487678047520411908158566291320666749988496400319396880196302286914088704001)
        else
          if y<60 then
            if y<59 then
              (66548000279672779047159667144803449062717017721725755811387818606693958590727765104736790639643007230756833537664321509867717679047590376273425567691582469170243198823211801175331551812742021120, 8781279325598553076781643728359337011050404293011761425912424039762464471827701154085001338142826301193572478843273963833000750461751259805995915165159947476030856017053835893360178054145187299847663828390917596708900325386639079809562324121465004236603557568099253599011325484288118205250930885040080498388352084989050559854720065090434388954495510734629714312946733903211109774223249006546456702243364126078903584136781491730829384988308082816767855115128372175604102158882170428372033519598791357305414459458719528970545817588282465205117288154704509602503439710557880299220227473725210619599464962848923203593709910595399172868235731667517503366809519230650811942767261171949125469495586286532323206629348097804031939835416476741144787614543556408144928238491340024215656458844897798546841262809149896815269992341893008408622781239315449082837167007452708613524468388766458991982424212251595105334673758534559583440117656090704307626916308335061217871052086941991443592908715151637011983940760428955741545736015395829842228515160447749750755062284691570031561373116298231500570472274690264319329534815866205910788261779419981875335606687955854339662389436131910827916802423468951497907092969985025292061227429382522603076587976781951627909782888789526648976793578657190734305541775285669086744291605015495523492315180677498111207082278872916812544366286379398181579403637489144583001838809518600417654417724987010468072642203195355488036778835717273205779725642178247334290455384781713488043870804457633408076879941681703971585887007457726519952884897660645741161916401423252279730215741924605936443408715639024470078903148940043810273028075212805176556891446503500887871569625591465470221287898395246521264809326226036374200318157573466634588046787968722123190878596339135606748772985414838267359181160910318214444565760506199821052084500245960930766447126754147667304603802101401423012915435333108210126127639698503496363867639465835125362)
            else
              (7306288220665462371239282679664261109044492033394383260530895055694914859663011105919584727274481182769549905628201682416000389204425717045016164658365007354533676164835953942069248, 170855672036361657210565917125796411706791655731954170089533731948652610546345911585888941046549521715074707886732278962410857852848783605208671578756971126582460661335369160516454155618937485268727384520721068864701802429287179536358412259293657591684494234688206375335214952124899654915059419787739572871571736819953677056495686284588065622740412102454556371337486561214768952942302715248978940666056045465137081380609113951739822048476304746438741569557906280328002569984059368998900199015843005268644456108335940597959760064466892049261180063896600531622347290907697248483087768742465849989269953813639315062394759420078836180386855502180279798736554666909358424870389125468469303636873149605731664065964253190507528610675261308560296982183060194674662957392157121829208217369007614543287202853473726605047551611936856077240112891307966899847781504786929771018734772992904086903120760711328220529332772326234842244885831161764115404174146265996308552146934760969835574911972452513283207570986129019171081312216136954495062393131634407204683350558067565642910319693446075736296553100545321341938524298747033623349981287513331778358905371238976985309252211806959565223527011220874898917018295953900938353370790882736196869862580775358943836871979227955795169256192559795100463757609140929189381775901075965667484678511907910491052690780315072883429558333488415012969010795255921965391107250207503096407215846231355093203115546483394927829945528854049358574821257184564580419005772712746236346053735659199149239617265675336443751914401065351665236340138436111090469041201448188654627091854696852634538756751416431776224652970030834063112746935474932781910705721019907271593662986838366740135027069374725482168451549618)
          else
            if y<61 then
              (771199979674370405786668317759830099147884692512396975450238534121892472516277461359782524843885072967709144690447542931905560432245336882636997495762318992930798567424, 17762362164308053841477385654073001049050794291278415996998870728190953364634517932047796508291020744471155733538507159859617999412424877978269003152685148166297654533679115568675694325634105224354606343550777075838882016022112639165386026188340558631027975317816139211870013809722262028558713839888166160510288248359381131827254528910183563314511039858140489609417089667332464982043845333070163263940169389960684802844566892389710756589544052533686548740608502710704723384792898727930682035574411356765553317174553768904741935158403177556994592305121775426770163715965891635919241036670444899429408451220399718210184010888356892993221099372934357674438498032965764827199771335334977324272032717869989620461349369852167425105311137288178988476861155732996234037028763637797588552086896617419605003191171838714057210572265341545998618183937800870119672678738006898155439113424764912102348359419751733772708585205163126879144907049183505825419322357646302935569511500189658392407309072644416749249730227986008332082592916503960978836467804237521983401970496733441252157651043990529284893830437947347548746511051083060704936245356809461599553488036267178294982399099773248586313660227349073716361822837137475325258790064182637078304435842598841488229102489519925404406946937742036597807965117394252762432579917944955531219367285715280596570980882339293076007452542186492657277437125613053341018149127669476026470157225831296798125427142789663889162407304582539654886815678361093352420765226228401793847821978196144944079897436428089370932703918267398034359521118159164480486695819280300343713762296628286420069341421242)
            else
              if y<62 then
                (80971395745329361076488751327102452267809625846229107035271411254096834823973555340545563786245392834171973124255099972075382801294849986723201177606291456, 60281798950266466136657231734435801147561233393364123424638329321452763608939223248591740448006355770581056638219087635777507185717143925366532795826301356958673813206983216031781490931049938380060376967603144668479212264781454578378697957575148878916184561343199336781361445558039801985001511808332545960038289304461570087839435049752500446891284105472534289228432066247010657999075010556365838625762888636042774270891503734516297853639341461743503518993653010810625039514254699338761682653491246926193830417882507798662895997194055050712621061743920643745018673770557688682960269578205019803755559263186556669095875235475005213498519058526005990963496542666963798248880311305199904436875689035741622976270763516106480368893418447006359615991454760739400386800493576242802514661078012382444312123518736818370513906897825786300472679723268169494148588616650624522451222532049987480095049766922848440704265688499137377122427928579322858247981773097496876356135006779889437681802125867073968553643807292603733863226253999501296973263070367490700229768439176083690883217002374570423779792917946560228013856302465942816151937639398956311882536867639041051886838734556013567119315486225936986317146432087556636785534061699454775694246099847584550709252796329693041529827049135393361144245613157076912495241760168173204840721693350548403895416121148913305073164833078352908731729807980597362481910232993207085447306460)
              else
                (8437284202691333002690326423977428961417926447390448345528119583095950065571583327746145921547373653575682449199629700282453168635352023826432, 1568570983663451128681316790360242308963602799255865692458792059228437670730910525348452803013567250023956140625906732043964160906580372475271472573501311138872303449192115771191452051275394800520448912996707260468159809961557378328768531081706291964907569377378750580809943749543889869480370630663498104097104996706958479933883350027183845807488115313166297532287483366564442450370660566221720916449586266658307888430886243479267187909577476847675351555755664228169900915454629256767166803702985983390773508943121146753401430262272650006668226602001878236439441275647536409076738343635894636931866886552453723475375328203914516149727009426987964821288670610195345627827032077257511743767487560248213909614587416844754456023629095566559982565348096259771627974981334252748558986042310292830600145215139872382835996554014959262503437465103273408051989410299703744184798544689570176800806273015474263727484718162611487670621638201804392555991393240619389989420364608840831916341418403823217019647596077772328014262186045099181928673174655157186601682543874101254922673509247248743983385253164567049870593348859019406370529246363692000242977798069477649780953696680795917459639419911136670419662900020686858972672288740397848100452059170577370712468676145664424120804801525570341119479692118156749887211400)
      else
        if y<68 then
          if y<65 then
            if y<64 then
              (828562511790086441233061186001134779684170312096927252220251413501237679744595121434587349579054582096640952013387582013283500032, 7882508278537312918021151619875865398226803415150814429916050036925208086047395827919203923309476422979396957696693966754003716965951449778094128573222234824242451568579899990205322097478766012096929577391818346487895216380384661965808140210360306197238172970190831534542738356897931033789500047772927714556257716390733031477602018524846569038507920223643803019051716393512583194484336277234916304135200312689409731956350938922015194104534056491611187889860404110168990097656253015689946302560094509171211285139732261509093704344172633587749824660506427661820379523999070913246264600824026922168806876605755748145210359637983056857317520963606077961597676532047690862024311969202343850799424789835022521391290690059369670236548626089973365500492757454998533402436295335444823513735021760686332767570448970902528604461695342889563963584771420404717304958104028535702563526652806925959112252090082683080748564147435067623576163018724264864259960886236224291561710329747061617870676675022518816755866237377088272077680742544664283407141676424531321542877992744974565371980131093688622099101052696855439)
            else
              (108895470575962354671029999776081636484202194237714543407521412491684900332685424037490509498873485330949369507086336, 174351957738732804742664009241376642233547399953754671007436784244799207242145967303474741400939371678366011961922569298802630822881655718736805023272699479938154835854719892302158120987206898084928618610545538412250207423949792853007705276066700611920736252704267312300950190549171173326751730216410473432144165359004618782250015436276414116027371304442965597711256478466337176455744889516183405315211396162235653598415680413903428893978282295513280285358683102942586718510663952109193000932492229533470647820136522749000812643862092206155046189550110085585624826514389441171339584454236582581114470750587844731675908399580280298965528897527415933076787073174611614098606565141651060992421684763450165816270524684421983594078475628978321536073855508732465244920483153886380921118640375290183975263858170066401372467293623742788031332872449722633709111610401816910754107675069618267812451085646809576845082977999094314578567453596764251057227318243305343893403884887404890265515271948140249717609017997704457871711451710)
          else
            if y<66 then
              (10131490080983539034978193828314717306037553947209274139670106268320622666858316551866750251994556661760, 52698968864691455676256866530284922742890654534995019336240132847958449504723812853202546153050064247303041118194226690019137050718372711945021958994977192005574176825992143853237077943165466670352927677698094484204948248539807324086008603237511758388867782378335588124147776252872361029103555386841604724217971154958181143066590653084185088034513128108326863887101037268280450432963711852243389657089279791627740193924594435795637352954087916528867164908800355946110961454114359975836111412096308592232487403789579907589452508544313721110764662382284812820499352149667702077290839936268596944933376408061727145377096192143085278196456452028319154403601110464133379344382601957050246110168150712330863390385453389006678300242293803865843435814318564032059386780961698450384231067861282288745965929998824521320425961459804059664859060954381641535009636792691184536538976131739227)
            else
              if y<67 then
                (1150822847002688045595426637181680950074875990402284155899217506319448277649869070002421760, 11628742577732255898922504875062453196633580837462328229796350580717259507975908233892174348659913561057438795294367405722549599309658214975410977891256265240677479486411327640137608687945626453752694290448851509135429673411422195502535648720719586365543302021037133399125647665279438738390966793880287689922492320495091907014612888980613556455230992024764770233818267050840191309293623061994982618259091351955030874586020798442228167932953679519541733464330309417267231134392031616273427750035055287596809709531104091225702328698586983726334363341753626906334808854737112518018315074349579618215151187223204388950738361385678697075137990840987792960439473871510762815622590317456150913119293814387089666295424280607642029447311506220457280164985173495)
              else
                (116246348471948322988887207680961650195459109525884243470409313721430758129664, 2028549640415291760038316383967682674051207848168839049653246951531106031264106417366148871547056607631510773278524742253992962226416928630658052723625106039487344051624143966957548107413460074456269750267570526791673432011996937759661142747262930530192634589833960390135190411841616596631437240893552362649013742877245803763419036778337350297951142536106605013953338798385018788494610881928525191098445158593893088736269012702543014990182302184476269428158258078444857012215766843091994945709657851141097135460364598049332433323116420912855864161241051513838867005397903685923755001770078223520098793110234491017163322904166293)
        else
          if y<70 then
            if y<69 then
              (11557325967480869391563888185295766032505929378290378052484988928, 3077696510856779557222462358786286578186577239862902313964426070591798557203212129433573530204977869960363169231207345085079693612951618801248290415816018876068942824081871777488874679598483761063267938831112967848146286112673163631265163381843282809559110695588951585459696901623315476368640459368773433445612611935428524555660589554876711823840581414096799128939897997172858475248980051654581900256217329858911129627802901454113224977192827312765819708415991627881551627558128172595875505551636435835679903)
            else
              (1218918324260926018720236818247483458771531939053568, 45792840604102272368569606841645965427996631004765290653761411821753048743385427477613343322549882004408257294430139878322786057225865543690863206171070732089177744449877107606686961982402314828174260257003363561601187974855347125065532921095994786632457719182957706489504539958523909842810855568406467295441826709449028649735330888972993015789217323517531330696442211142940129947375)
          else
            if y<71 then
              (117141289961957710646995082926015119360, 2019704698476450983420787436416206582200453228717478598415919315139436267034304459588240884377345299604547675153009360353846635496089196456031130138468831896910784564735694294874817688126682700088511252136572039260058382810391833918986644636926311195618780187342494108492178895875750115)
            else
              if y<72 then
                (356255339770995933184, 50533051860992999989457565446412381648644885154384006991770595896467060957890343406430982345932190874091829149862640448805154244464848673836707797858731027978602106937728275793019451)
              else
                (131072, 1)

def coeff : Vec3Z := packet43 36 price tax extra36 data

def passRow (y : ℕ) : Bool := lane (screen 36 extra36) 72 36 price tax coeff y
def checkAt (y : ℕ) := squareCheck (screen 36 extra36) 72 36 price tax coeff y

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

theorem lane37 : passRow 37 = true :=
  lane_segment (@segment_join (checkAt 37) 0 32 4 (@segment_join (checkAt 37) 0 28 4 (@segment_join (checkAt 37) 0 24 4 (@segment_join (checkAt 37) 0 20 4 (@segment_join (checkAt 37) 0 16 4 (@segment_join (checkAt 37) 0 12 4 (@segment_join (checkAt 37) 0 8 4 (@segment_join (checkAt 37) 0 4 4 row37_0 row37_4) row37_8) row37_12) row37_16) row37_20) row37_24) row37_28) row37_32)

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
def row38_32 : segmentCheck (checkAt 38) 32 3 = true := by decide +kernel

theorem lane38 : passRow 38 = true :=
  lane_segment (@segment_join (checkAt 38) 0 32 3 (@segment_join (checkAt 38) 0 28 4 (@segment_join (checkAt 38) 0 24 4 (@segment_join (checkAt 38) 0 20 4 (@segment_join (checkAt 38) 0 16 4 (@segment_join (checkAt 38) 0 12 4 (@segment_join (checkAt 38) 0 8 4 (@segment_join (checkAt 38) 0 4 4 row38_0 row38_4) row38_8) row38_12) row38_16) row38_20) row38_24) row38_28) row38_32)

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
def row39_32 : segmentCheck (checkAt 39) 32 2 = true := by decide +kernel

theorem lane39 : passRow 39 = true :=
  lane_segment (@segment_join (checkAt 39) 0 32 2 (@segment_join (checkAt 39) 0 28 4 (@segment_join (checkAt 39) 0 24 4 (@segment_join (checkAt 39) 0 20 4 (@segment_join (checkAt 39) 0 16 4 (@segment_join (checkAt 39) 0 12 4 (@segment_join (checkAt 39) 0 8 4 (@segment_join (checkAt 39) 0 4 4 row39_0 row39_4) row39_8) row39_12) row39_16) row39_20) row39_24) row39_28) row39_32)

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
def row40_32 : segmentCheck (checkAt 40) 32 1 = true := by decide +kernel

theorem lane40 : passRow 40 = true :=
  lane_segment (@segment_join (checkAt 40) 0 32 1 (@segment_join (checkAt 40) 0 28 4 (@segment_join (checkAt 40) 0 24 4 (@segment_join (checkAt 40) 0 20 4 (@segment_join (checkAt 40) 0 16 4 (@segment_join (checkAt 40) 0 12 4 (@segment_join (checkAt 40) 0 8 4 (@segment_join (checkAt 40) 0 4 4 row40_0 row40_4) row40_8) row40_12) row40_16) row40_20) row40_24) row40_28) row40_32)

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

theorem lane41 : passRow 41 = true :=
  lane_segment (@segment_join (checkAt 41) 0 28 4 (@segment_join (checkAt 41) 0 24 4 (@segment_join (checkAt 41) 0 20 4 (@segment_join (checkAt 41) 0 16 4 (@segment_join (checkAt 41) 0 12 4 (@segment_join (checkAt 41) 0 8 4 (@segment_join (checkAt 41) 0 4 4 row41_0 row41_4) row41_8) row41_12) row41_16) row41_20) row41_24) row41_28)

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
def row42_28 : segmentCheck (checkAt 42) 28 3 = true := by decide +kernel

theorem lane42 : passRow 42 = true :=
  lane_segment (@segment_join (checkAt 42) 0 28 3 (@segment_join (checkAt 42) 0 24 4 (@segment_join (checkAt 42) 0 20 4 (@segment_join (checkAt 42) 0 16 4 (@segment_join (checkAt 42) 0 12 4 (@segment_join (checkAt 42) 0 8 4 (@segment_join (checkAt 42) 0 4 4 row42_0 row42_4) row42_8) row42_12) row42_16) row42_20) row42_24) row42_28)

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
def row43_28 : segmentCheck (checkAt 43) 28 2 = true := by decide +kernel

theorem lane43 : passRow 43 = true :=
  lane_segment (@segment_join (checkAt 43) 0 28 2 (@segment_join (checkAt 43) 0 24 4 (@segment_join (checkAt 43) 0 20 4 (@segment_join (checkAt 43) 0 16 4 (@segment_join (checkAt 43) 0 12 4 (@segment_join (checkAt 43) 0 8 4 (@segment_join (checkAt 43) 0 4 4 row43_0 row43_4) row43_8) row43_12) row43_16) row43_20) row43_24) row43_28)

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
def row44_28 : segmentCheck (checkAt 44) 28 1 = true := by decide +kernel

theorem lane44 : passRow 44 = true :=
  lane_segment (@segment_join (checkAt 44) 0 28 1 (@segment_join (checkAt 44) 0 24 4 (@segment_join (checkAt 44) 0 20 4 (@segment_join (checkAt 44) 0 16 4 (@segment_join (checkAt 44) 0 12 4 (@segment_join (checkAt 44) 0 8 4 (@segment_join (checkAt 44) 0 4 4 row44_0 row44_4) row44_8) row44_12) row44_16) row44_20) row44_24) row44_28)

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

theorem lane45 : passRow 45 = true :=
  lane_segment (@segment_join (checkAt 45) 0 24 4 (@segment_join (checkAt 45) 0 20 4 (@segment_join (checkAt 45) 0 16 4 (@segment_join (checkAt 45) 0 12 4 (@segment_join (checkAt 45) 0 8 4 (@segment_join (checkAt 45) 0 4 4 row45_0 row45_4) row45_8) row45_12) row45_16) row45_20) row45_24)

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
def row46_24 : segmentCheck (checkAt 46) 24 3 = true := by decide +kernel

theorem lane46 : passRow 46 = true :=
  lane_segment (@segment_join (checkAt 46) 0 24 3 (@segment_join (checkAt 46) 0 20 4 (@segment_join (checkAt 46) 0 16 4 (@segment_join (checkAt 46) 0 12 4 (@segment_join (checkAt 46) 0 8 4 (@segment_join (checkAt 46) 0 4 4 row46_0 row46_4) row46_8) row46_12) row46_16) row46_20) row46_24)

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
def row47_24 : segmentCheck (checkAt 47) 24 2 = true := by decide +kernel

theorem lane47 : passRow 47 = true :=
  lane_segment (@segment_join (checkAt 47) 0 24 2 (@segment_join (checkAt 47) 0 20 4 (@segment_join (checkAt 47) 0 16 4 (@segment_join (checkAt 47) 0 12 4 (@segment_join (checkAt 47) 0 8 4 (@segment_join (checkAt 47) 0 4 4 row47_0 row47_4) row47_8) row47_12) row47_16) row47_20) row47_24)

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
def row48_24 : segmentCheck (checkAt 48) 24 1 = true := by decide +kernel

theorem lane48 : passRow 48 = true :=
  lane_segment (@segment_join (checkAt 48) 0 24 1 (@segment_join (checkAt 48) 0 20 4 (@segment_join (checkAt 48) 0 16 4 (@segment_join (checkAt 48) 0 12 4 (@segment_join (checkAt 48) 0 8 4 (@segment_join (checkAt 48) 0 4 4 row48_0 row48_4) row48_8) row48_12) row48_16) row48_20) row48_24)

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

theorem lane49 : passRow 49 = true :=
  lane_segment (@segment_join (checkAt 49) 0 20 4 (@segment_join (checkAt 49) 0 16 4 (@segment_join (checkAt 49) 0 12 4 (@segment_join (checkAt 49) 0 8 4 (@segment_join (checkAt 49) 0 4 4 row49_0 row49_4) row49_8) row49_12) row49_16) row49_20)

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
def row50_20 : segmentCheck (checkAt 50) 20 3 = true := by decide +kernel

theorem lane50 : passRow 50 = true :=
  lane_segment (@segment_join (checkAt 50) 0 20 3 (@segment_join (checkAt 50) 0 16 4 (@segment_join (checkAt 50) 0 12 4 (@segment_join (checkAt 50) 0 8 4 (@segment_join (checkAt 50) 0 4 4 row50_0 row50_4) row50_8) row50_12) row50_16) row50_20)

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
def row51_20 : segmentCheck (checkAt 51) 20 2 = true := by decide +kernel

theorem lane51 : passRow 51 = true :=
  lane_segment (@segment_join (checkAt 51) 0 20 2 (@segment_join (checkAt 51) 0 16 4 (@segment_join (checkAt 51) 0 12 4 (@segment_join (checkAt 51) 0 8 4 (@segment_join (checkAt 51) 0 4 4 row51_0 row51_4) row51_8) row51_12) row51_16) row51_20)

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
def row52_20 : segmentCheck (checkAt 52) 20 1 = true := by decide +kernel

theorem lane52 : passRow 52 = true :=
  lane_segment (@segment_join (checkAt 52) 0 20 1 (@segment_join (checkAt 52) 0 16 4 (@segment_join (checkAt 52) 0 12 4 (@segment_join (checkAt 52) 0 8 4 (@segment_join (checkAt 52) 0 4 4 row52_0 row52_4) row52_8) row52_12) row52_16) row52_20)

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

theorem lane53 : passRow 53 = true :=
  lane_segment (@segment_join (checkAt 53) 0 16 4 (@segment_join (checkAt 53) 0 12 4 (@segment_join (checkAt 53) 0 8 4 (@segment_join (checkAt 53) 0 4 4 row53_0 row53_4) row53_8) row53_12) row53_16)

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
def row54_16 : segmentCheck (checkAt 54) 16 3 = true := by decide +kernel

theorem lane54 : passRow 54 = true :=
  lane_segment (@segment_join (checkAt 54) 0 16 3 (@segment_join (checkAt 54) 0 12 4 (@segment_join (checkAt 54) 0 8 4 (@segment_join (checkAt 54) 0 4 4 row54_0 row54_4) row54_8) row54_12) row54_16)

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
def row55_16 : segmentCheck (checkAt 55) 16 2 = true := by decide +kernel

theorem lane55 : passRow 55 = true :=
  lane_segment (@segment_join (checkAt 55) 0 16 2 (@segment_join (checkAt 55) 0 12 4 (@segment_join (checkAt 55) 0 8 4 (@segment_join (checkAt 55) 0 4 4 row55_0 row55_4) row55_8) row55_12) row55_16)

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
def row56_16 : segmentCheck (checkAt 56) 16 1 = true := by decide +kernel

theorem lane56 : passRow 56 = true :=
  lane_segment (@segment_join (checkAt 56) 0 16 1 (@segment_join (checkAt 56) 0 12 4 (@segment_join (checkAt 56) 0 8 4 (@segment_join (checkAt 56) 0 4 4 row56_0 row56_4) row56_8) row56_12) row56_16)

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

theorem lane57 : passRow 57 = true :=
  lane_segment (@segment_join (checkAt 57) 0 12 4 (@segment_join (checkAt 57) 0 8 4 (@segment_join (checkAt 57) 0 4 4 row57_0 row57_4) row57_8) row57_12)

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
def row58_12 : segmentCheck (checkAt 58) 12 3 = true := by decide +kernel

theorem lane58 : passRow 58 = true :=
  lane_segment (@segment_join (checkAt 58) 0 12 3 (@segment_join (checkAt 58) 0 8 4 (@segment_join (checkAt 58) 0 4 4 row58_0 row58_4) row58_8) row58_12)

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
def row59_12 : segmentCheck (checkAt 59) 12 2 = true := by decide +kernel

theorem lane59 : passRow 59 = true :=
  lane_segment (@segment_join (checkAt 59) 0 12 2 (@segment_join (checkAt 59) 0 8 4 (@segment_join (checkAt 59) 0 4 4 row59_0 row59_4) row59_8) row59_12)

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
def row60_12 : segmentCheck (checkAt 60) 12 1 = true := by decide +kernel

theorem lane60 : passRow 60 = true :=
  lane_segment (@segment_join (checkAt 60) 0 12 1 (@segment_join (checkAt 60) 0 8 4 (@segment_join (checkAt 60) 0 4 4 row60_0 row60_4) row60_8) row60_12)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row61_0 : segmentCheck (checkAt 61) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row61_4 : segmentCheck (checkAt 61) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row61_8 : segmentCheck (checkAt 61) 8 4 = true := by decide +kernel

theorem lane61 : passRow 61 = true :=
  lane_segment (@segment_join (checkAt 61) 0 8 4 (@segment_join (checkAt 61) 0 4 4 row61_0 row61_4) row61_8)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row62_0 : segmentCheck (checkAt 62) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row62_4 : segmentCheck (checkAt 62) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row62_8 : segmentCheck (checkAt 62) 8 3 = true := by decide +kernel

theorem lane62 : passRow 62 = true :=
  lane_segment (@segment_join (checkAt 62) 0 8 3 (@segment_join (checkAt 62) 0 4 4 row62_0 row62_4) row62_8)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row63_0 : segmentCheck (checkAt 63) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row63_4 : segmentCheck (checkAt 63) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row63_8 : segmentCheck (checkAt 63) 8 2 = true := by decide +kernel

theorem lane63 : passRow 63 = true :=
  lane_segment (@segment_join (checkAt 63) 0 8 2 (@segment_join (checkAt 63) 0 4 4 row63_0 row63_4) row63_8)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row64_0 : segmentCheck (checkAt 64) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row64_4 : segmentCheck (checkAt 64) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row64_8 : segmentCheck (checkAt 64) 8 1 = true := by decide +kernel

theorem lane64 : passRow 64 = true :=
  lane_segment (@segment_join (checkAt 64) 0 8 1 (@segment_join (checkAt 64) 0 4 4 row64_0 row64_4) row64_8)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row65_0 : segmentCheck (checkAt 65) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row65_4 : segmentCheck (checkAt 65) 4 4 = true := by decide +kernel

theorem lane65 : passRow 65 = true :=
  lane_segment (@segment_join (checkAt 65) 0 4 4 row65_0 row65_4)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row66_0 : segmentCheck (checkAt 66) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row66_4 : segmentCheck (checkAt 66) 4 3 = true := by decide +kernel

theorem lane66 : passRow 66 = true :=
  lane_segment (@segment_join (checkAt 66) 0 4 3 row66_0 row66_4)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row67_0 : segmentCheck (checkAt 67) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row67_4 : segmentCheck (checkAt 67) 4 2 = true := by decide +kernel

theorem lane67 : passRow 67 = true :=
  lane_segment (@segment_join (checkAt 67) 0 4 2 row67_0 row67_4)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row68_0 : segmentCheck (checkAt 68) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row68_4 : segmentCheck (checkAt 68) 4 1 = true := by decide +kernel

theorem lane68 : passRow 68 = true :=
  lane_segment (@segment_join (checkAt 68) 0 4 1 row68_0 row68_4)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row69_0 : segmentCheck (checkAt 69) 0 4 = true := by decide +kernel

theorem lane69 : passRow 69 = true :=
  lane_segment row69_0

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row70_0 : segmentCheck (checkAt 70) 0 3 = true := by decide +kernel

theorem lane70 : passRow 70 = true :=
  lane_segment row70_0

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row71_0 : segmentCheck (checkAt 71) 0 2 = true := by decide +kernel

theorem lane71 : passRow 71 = true :=
  lane_segment row71_0

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row72_0 : segmentCheck (checkAt 72) 0 1 = true := by decide +kernel

theorem lane72 : passRow 72 = true :=
  lane_segment row72_0

set_option maxHeartbeats 3000000 in
theorem all_lanes : ∀ y : Fin 73, passRow y.val=true := by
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

set_option maxHeartbeats 1500000 in
theorem numerical36 :
  let k : ℕ := 36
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
  have mass : 0 ≤ Mass3 72 F extra36 := by
    simp only [extra36, Mass3_add]
    exact (add_nonneg (add_nonneg (testNorm_scalar norm36by1 norm36by1_valid F h0 sq)
      (testNorm_scalar norm36by5 norm36by5_valid F h0 sq))
      (testNorm_scalar norm36by7 norm36by7_valid F h0 sq))
  exact norm_dual (by decide : 72 ≤ 78) (by decide : 36 ≤ 72) F extra36 mass hz h0 h12 h23 rows
    price tax coeff (by decide +kernel) (by
      have hw := all_lanes
      unfold passRow at hw
      rw [screen_extra] at hw
      exact hw)

end Cut36

end ScalarDual

theorem OMA.solution : OMA.R_fermionic_k_body_purity_slater_maximal_R1_H2_R3_H4_R1_H1_R1.H2 := by
  exact ScalarDual.Cut36.numerical36
