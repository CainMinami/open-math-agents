import OMAReductions.R_fermionic_k_body_purity_slater_maximal_R1_H2_R3_H4_R1_H1_R1

-- Step fermionic-k-body-purity-slater-maximal.R1.H2.R3.H4.R1.H1.R1.H1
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

namespace Cut34

def norm34by1 : NormCode :=
  ⟨1,
   7,
   (digitsZ 2 15),
   (digitsZ 5 264),
   157521580775037792254036846107480557620838133657741064114016780323121115935551604596137500,
   1,
   524861907142425923790450771230125217992632661347593225627903912036639558297257946514330150000,
   2205302130850529091556515845504727806691733871208374897596234924523695623097722464345925000,
   (-42163659734817303217714197235951652687687264777240827607964057713800680000),
   (-177158234179904635368547047209880893645744809988406838688924612242860000),
   (digitsZ 292 13225552010809751531771642682809426182739858794068899541654190615642318779489601187533677187100630536927048633186180690839843744358635789331662393061167796377710000823006238231),
   (digitsZ 181 82231535274653131840834993858899285471819915171711137117493789311209495436061023853716041787364916811138883725843611829157096406163444300451076365073788531486443315249433102353609040945398397806110638953466091426052982045109892422808585765097706163775437812132397396560538203941260570987020539653634424166110844978844739102504200811421619500632982692036137358470253790299242662295888446895872655601095488083278045500493423955690598207434087953112170117259256297508734172577722449655772970653481540779631243224874686044007847312705064065641253629241853075009269902345382461349889817768414300814596126952437557455178090727823666230084910812193648244853772482926349571278663420018162615548759718429002853913282382494817792455903856703820666178251897925601381554436411935513830448027344269407082769309723040811253107503108102605956266308582026910895179332576156378768185255708493798730479796579210158156438626657343808630226633488962029685335891675864966936520311362606780381051408107145764761251857327308610714875804120081442643368089835080580582414347705382500968643048913605779693414469215824888237341194364129935824403353487152831544026729414589314889172259553451925989496029073858436525792884000013887204577610470164976948371212346689293054155785107555288979329701078092171328587943844647673073864149256620005034801847887438622813636991894498487438681389409729435545637823269062785621445124648118276445352051219760167507128309201032464323599216228918963277846929277768956769317820907105434994731127567887352341108719777686298799822297660599816300764077745692328276873283250648969447524503808765985288205260506789247582840547471019857828863970428536083554238995994221056553800004401161745486720722795803374250312264497724156527884040978747265439755935485793575226710433647790631130587799712131157901690112877668648923165208101110944316048971876994405613900156854572083597754806490141508926499265657586387392)⟩

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 18000 in
theorem norm34by1_valid : testNorm 34 norm34by1 = true := by decide +kernel

def norm34by5 : NormCode :=
  ⟨5,
   176073730560,
   (digitsZ 53 267014083021864021838917628253311382832152433408899835073177915639895432252683986981882199894484),
   (digitsZ 45 318377691711866997835314672554344124403461622787905920553852115189566477097095168),
   1004557693718699248954439528349295173866888981975405446563088896,
   1,
   324641287144119063427879910464612033681052394045279288255922550155635757420986661807639756800,
   8898073150075316020345981675935237767090580458974719536826281437933109401051830681600,
   (-26079364077956180686344328129246359402703074244446450656225182393470812160),
   (-13389193547337796174511615269621376103148115530018837050478276116480),
   (digitsZ 271 1491546055430911596578625852941895531609619532913258085210761669022059961734315822648491238810742397562250498986276502725910615980064606657390035242845961952086354568927536883854674402852007701498188285976371313643693785510652058273119897067794010578939099798519523084912968061053322639897102135829324608026408878268145078256813771073492192430841288778613211279125103842725163720681269200754301117396449359203306955257702326693199451257850212299460775849169087110397957280664712268220889136),
   (digitsZ 188 5371162093633248593942666917378955702047910783221117426893924378425991115800808222666382787550329956461771480694817282678083054372719789357012826936522579185190147219217613485869318279136498172278916106594353475281825693741880933591395575866664505527376613999985959638579773960135440178942096586028991184656819437323289306152937334607315178087575265240242944414710267103329146949068082222855110301099595495256184538477635947583140669965123692885862896707796270940626117216250154993271158891724136920055213090275535239128785795411751520244757292913453121898204757094747762444995163803493664396803791919958918069011855751004098440500822866015565366562392041441296152175812127739874665127265102070352816788659043204354184621896056152665292974421658033410952277882653895212236645283692645622754517322973409923257750478345968784664781488879626694582236725796916388357803931936991460228581190247389318071818841993796127752280558540436993038003073981254142728995476924080249993962158608092115627830555777370605955427792188723094490457538633937947478207758846152287582778085582170113931722653607205488605093418384919494148708164148120963007948929624685966156682915846557956305958924001610354208907089632023230325611171311217379374749442165870268493690868174635122758877089540160604040913783550803849680806426643623099429322537169765935572828070642220297802821391810510393830233488458657965171537658898747095388676960547874220209539983297270646585521976339623661823022705105975525831218342247389973673302802747058533877700045058626124318130226985015528198556362893425762898984964133775625255542054326414035991201463403830093213251195924812615593883167297782831830176747848087798756675555882173266404245686323627571629064208953471600769558372857807290349510743117525940612032331492749331944846895631600049210082947460929259879494344949485008386621714155507361771926009163290482827493900482818064882994280315784883592129941351777917724493730061404587142775812657931159358752310391488267681792)⟩

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 18000 in
theorem norm34by5_valid : testNorm 34 norm34by5 = true := by decide +kernel

def extra34 : Vec3Z :=
  correction 34 norm34by1 + correction 34 norm34by5

theorem screen_extra : screen 34 extra34 = extra34 := by
  unfold extra34
  exact (screen_add _ _ (screen_single 34 norm34by1 (by decide +kernel) (by decide +kernel))
    (screen_single 34 norm34by5 (by decide +kernel) (by decide +kernel)))

def price : ℕ := 113078212145816597093331040047546785012958969400039613319782796882727665664

def tax (y : ℕ) : ℕ :=
  if 34 ≤ y then (336071752121457381183923178505519123019558027367436412673510063335477089265457547102531233399647715597989343151694156408990728067471465792394604590767000955595351156934075162857220568221011946331854872727260768600553150263903500538113105433167218683627184520013635626837936562031221484083739050849251958727982007239871349317636525689145700134663445345383573252170347292484060506568587936374394674345320416291240526576941763357086272934460671714512112025774095199449869679102823728978305346782925168630342089421559836709805643706747668813446474883338906261263392176179201673947142971377302583101392495197807794290196326407927291783939528333794294931763193071398482331192502050736199069042035892934079844673570183854705493556345674409746794143982386971943523307508738881379196658216268892152061170092966839344078248966757735006043284547278100836629637623997258360896337453795999086712255902119392677557814505227502910785028874935010515330761067887063910497261451145797862963277892853117034751839128920207960734157358502578045117855317277152289849385537177327796488509419937585225502081090216896303553791201564285130930518805685590526910300185685372300954455132829430529124733460684377461340989699420120049291183290369623947119955244353248236829241542599486626235418834839201870279418648915937101926148561285849645172062278374278160639989558060409059875312266041715457908783065085200788995951359932473106510925213532961921982543237108083169670383090104289434206013434893825814954698713890991280675422150490074848241630462315702054809920251671028355449029355928782651471074176965699450224410992886816801684751481594190991551793972566582238123787478113068301648859707210478922862334226417283466709543261741756873402006729389403845892549687092341333696662539478323419416798646749365825247529552067892978785108529697242728657861411086548562046840424231059339833291976455034479570133742655051224625772760991736115391720563666167568773633803618082848972120241633073642580310087184772453654961604479058238215939369158434958182049167665682222697731886312256475619542521522751549323908451348828630099083041723830380242163653633229759811276577985075126771202211902767650495933828996174598782823016330131747254776993903673911317879949431478578374639232403041782832883310661379342844496453718935112610804293118546461271932762441188527240007163031925178391009855970854048745721466634787578263800497866809990217484822410736019073136108102997550668360452364172917517347294661646222335570948442732625236224113381795533407402622644595604730687300406309464853524891603512995408696381431069377619637665803164939607493379431888241341984424119086843320742847099840539558245068922326550389552193394555565067255290680690653229482562410346737897072350952591597830233838712187252901056925482034259351024088960094682651797083417605276659948537168352453712927515131191506580607215981003858699897910032404284467662479733450536564235557163678980797100668159306380366887811240977121695121843472289879043015352639029407705520093202776409304276981710655720928310964413623730358766837070979000564264487773636297647604607702334866299952298314482100144989339762586244181206050452311209844057835280027404063496332671773311068342422298998340480351623484518065922518557881691070149342916055851422552862378979531995841661899309478855213684192001101937011425220074400066829742158494302208 >>> (328*(y-34))) % (1 <<< 328) else 0

def data (y : ℕ) : ℕ × ℕ :=
  if y<34 then
    if y<17 then
      if y<8 then
        if y<4 then
          if y<2 then
            if y<1 then
              (40239104, 249689180148678229044707961317862162913529563433070885933210068481248134460186172532279067810)
            else
              (13325486224797270016000, 601432610761404745351056979868922412701220809138888021060362235457224772904887925407799805809535226101454260172811329604508966611797133216013711577913134755472451748849794859509851933217347774401652974287325764684452388300879232330981640391473311281228952639730913468223106944547862636516396635884792908490920657009840288515320931211879487534119272638473695714876824828519999542068233935690658668723334568648431263405801678371343170655921680901879803429337087365375125169829204289861172770601303296457663666779518268223942160309982582414682944617149277462999210772718256151333141734193901081406670399523098567078545192554512732772067946518671251288297349501066843198109506892008774238863627649029841607677764274685651537254238376723388638250553756705604811149712912643692498100450352718228047129891418136434832096592981735754291417833602414086693077618904642457915998046376777461802709961995588147505972898817777356029946906806037322950167005665073942887780898756150393287015555123130396494941296002195196144349622002061276267083165401975052716767900152986143326600930374225993509437835357434788735724617792744348160331107406932987428083245737902413454660777880876785263744821170727310327995310640785161604363482217400202588053068582091241439946375207104867163428141417600495118389499096478525642030707435261191245765058684824962955394964567874197635851326812868965302272)
          else
            if y<3 then
              (106706081342483938404420747592204288, 6405091931921928730190355892658504557617078491043185463567443778557203472837864471795713212171852100476245126973389252920129965964312835248269733019609428195282484410954009327241832393700616747023488143716777517024163766261611733726070913404385614253118297214878051505810954330233102311195218751275216701418107252815973106637412618639614173458379835718309758887625392726978140552578856968145317078830350398303021042388921305347503378490471572179067548861394867349299520051737694977873499832380205740754137534130187574911733335387764311358329390705488598755727340916407539031271780397572575725285733756434682768016359281357515688174416823917845607880528422005273506901014482003288126345438313050833557574028488879927668348404995653093303298219182629323410507692154455613723780213477790063670561199905703742679613656567130279884667475681159614500161178913708364962180283121617938772502949968065041264138328985392514418205196288623144780401125000029536658406848912558124854648427011505709500650260157085456780244529620478313876162802942823940435645106649972830325210872136109122445642895616248302980562560715120844438934661001816055104950852663974597215272280661731112880340654101153572405147237283830115709463757026980951129267748234946894571477195813265143651347210808884457963860553168955380465435469182865939103045785947234008392925836129571615689975796958239611296439973631212391426563612153717962267147470011675466694104128682970103293244234135551730415771855055723098877192047055017065267248422820017778577018721405458296382156270410779163888896993954580611594766995481474535727650757112833295171415657725914804531112832788650641674643308904071967202793167925229384674420565631692101542695666115716532006477416602922532946405965848171162301164518748119112623960704581631497759011023385201615548075270743867522859172209290581259793236305845201655523138792080426456673459635061591312083858023091611369472)
            else
              (983377929457083221365726495618998209705060597760, 470572754873268792915938480484024555823705485351229502185805847729700092566591348629248082643782187780649845508337998169366254683464758509692603940639544685172112159292909058633760101739902245475377702885919427511070522314169405543809770797431909790560694975841645451350904308924294650581717279088934873832550633511746287717543918445943337255437302811397534856452517723529435093090801936316176125016046860528833980893480606830584525448916957431309397209674756460423637377132156110407815329124897834258486644067743813406882347185316701396847733165918178772601689550398539566343231745529141302570176220012828170464586676936269266555297102509219218698080940864768715556373373222025298837771904171918149241925377298947560093819837858474604325857242793291568718845385688276931288458282265881508803923144512343016019361059451472135858470744827110147870339460816041260889130630670661024992093940665182815073351572467718019780681057714223136689738072428086625977306726985527691593296790791345973053370688814362064838003678224871960591822818556121897507660454217790999118778543121747631486137558212477068184948762064962625659705181314216722750633645664232002988382037998983868408375289155854715786803352261379268285225410172344185189413535697434508238856922367865758950880894826862790113305137652173469904153284356462971952796001104283210793112775183297397822264010579823792289816534058113567621814894858933512294211404599273692963202406165399618244837246929588349266381326082136490761876182701136102121839837066609862472906714333100013884184594366790566067472500258104171389027465852321999431348456872646137220809841148765623323401598693367662493505826972741401829837515246125996237428326781692152784484201293678988624552947029027030529334040053966476103404595498771022354524733657609022883497745892220939842146765672336058713741408589467119628478185699775963841277636072263080728307057653448238076901601038113248978020202401817181918777341884413975878333805652741604812266181429831205574899821853352669639312954146659357448883153177373934618433380209323197135169798831814883244697775650040247240588264326887477947764838413713247328897992281754072618560356873927943619454785750693575372822732023455688631979955340950866002177693881938565155987704860037536458485685697925862201758571333450642888795034506499519298647430464908781443077900456973211361129531895420466513701676901985092291093423459815017567749439478359764603525690259481345570843508938982956550265561404003464303122519448351769516609701426133331301925757936878355422593941504)
        else
          if y<6 then
            if y<5 then
              (8244237471708574257994416993849142937330904632991408304553984, 15426569194661810819815901593841737819541025938615287306566263195243113448086463856406872523381784056116077582723897951940979535016828414689162844724673030360605904482110827407170968254267817373452197524551411793193217986688104850051681910532649929224296058773603432193523751386099430443985207228855306067867997676162828256266403772611853921466269769292148417038180495099520115737573889959723515832287295428666740757144815042705664619955778822533908598236384066288671075514576198352587821958535824110507786553019036301307043589753769394273669034019375805248791222110463485937344887574514307270996223183287368745793288972888216584657279208226293792370792653775892558547853761954037926405143234602479917058926012708891846578900345828665856425964955871680495421585922624883323543449908612089257458709301464419547651479406103113648290948460730500562231958495495310384816239242580026830425224979210332135137407447271614495191198643307786883257556711014349002153806781389168451500210375620040715876555809407258365529638602748147141387309377031399192976631631643892953909738433455686597265590874286674886076888751785066870788395862420339600710024946530739010241830506373325958731311540723537572724332382836524748893422360665638691205546564563365243340590273429072908811109051185767277233450476040985175052924856687690512192641546346282777953143116653938229708883062346518028926205958109955772042442360120045965740444190430514966850325993693448239865177643408563623754600621108719557386463413392890819113519700737133523756015253514105170241488480943587512553623602990826926491611223196612096234889015291591467851412161106172955212495133691269096228488810666892429079536459551960836398039186632286361931539600676608590555228991568253357188085553194865467020649830778328470186670394746507507063515664460044981885140305101455302429669557130672880367602567686359535875126648716450801563942612679589596695235404070821978339681633899527632760749971156542818113388974014750646242154907347578074755004741086910051830956817576443279095367528522623533786790514317128668213488220585792979909482529427164160401922434359425750040825370193563022934946769229482723625315882449149366344414825058967439919073723782871988691252270738476088208187472967049641810706242948677230031848797794070991422763752267701301980764696439323441890389485222342578185602337048960459077806255332832431594330684926820667694341951666488775518769183635683919981606679911204277592716751249097347203127080875147358650726674717201221453174245810197565393331459046610632566767486655984553469490272253169755402107371304592422040446094221446271918804891223665529582949229178542509166812495196141155735214971542808222468920161474067926285095812987743578108642532144439589347819263978851157878403995006884806297966453407351997236651276672641579347409378390782952189631978153838743772462176710710400345442409868932287910269625716522758325909748692662156271769081036978007194504268631827063387169725617313529590420665322684342910538426405652247776081365491142055988934230885740950746068576902151652593634757490879990348120064)
            else
              (72441243421936097058840138950116055670430678579484041327878169209246711808, 4630626352502255573383014869426244007318562820077761204174561722908018094724223144105547969238030504385073784489222192945426016226516909528408134779465556691342145811799472444998209126066142133511330102532651746486375273867226185477715748074676053722025254202339885094833979027396595851265730430352440081709164778848651181292375334492697874325133861539518987306729425587931355561457518330464959364764104367856992013231311741039892981013548399297960158594921573651895685796244478791765925946141893310584818582692959972322640279571734254464159449016657011568109940765200620923648820072620986596617404547335118427387869762157648846557036714770898398533956377947139527154493858878313194503017173424674786134048842413329149197600230829649069445937798415588549215476922722877775461330774424273364938422295175832989018186021721466859194714663377893643858938601284980995587096735639023321723194624716911744009557260447361259917416701199037304947414886791842278486346372353774309676390088439716312915420405164928087773621057139377051536499740225801880280335915646525358099530583001086221108013494261232817682361091977364232918588160772240685012879059068218773577118377425259828795591092774941728858226107876207443755013321736015380279965651768790896472677759192258829059518828117946960945048429213676190850508644096027023933955608132198587412693527872572070618758014415504833655937570868267399176186653521576956805678509480025831297046854680389290286705278393851883940922501456821536300952870560777519532927391811961733604403607798000013080446656744983572397268068317568067199180533858248333321580865847148621842740112070648020956106891579333273366594589570927545243190739538977586042756852175624699868607319364448516251819973101866973938286563161100139484974260382978795565405022878271608535993009917881865654896667415008053314211214414601218902089358903228410047973254117266131011106708799178002832516999549577603068145003710571226729895695300193275453489627325061185948594683615453359774892094920395079627440718584594136868158813865948039253829608691600716368365704376849684272153605444608811376606816221041310812988797282075148035859638580458941946511564430634436346386120068605103905070216700935163029457970973483740960288344027898006778008143867255178334321290040009209413987166899843099200784833802125077607500399701352038701138196597295949404109644668291766281588896956448527249663358123896101577420068812686993073962728132412389259480321723814043934179897978878186956881755211816240060583069711284282005853181961249546304481098020206679863386926027349362264807960857412196050469362204246507048024750286304010092587730238903183214949227493703212325565461916993022443905573924813058726956711636663382780166476615673948928780851066738328328651798949305821873690821531595721604129658139786891854955023671479226672037974881787806246261253957869870971374921537886875778092913261023830781987421719390541684198633664927011224226746282674377724390454906915404084072895421113463219046064844341322407136445327252713133176240167701783030827207668563964568034565063509073097219512174545970737770292099155217317605024325880296900217729406548038295501478741139326932504105060141862911545920824360334352475741838757984758808587472844031670096271359931990213519062526353053632765869763776180051009639796907061445386685875518755072517242316766291997824516125357562630729696700917991771141025068505537345442248507082087765525340455250496762596622747355123275122956497563989281777379242696057651671154000930959902445572467290447696673898496)
          else
            if y<7 then
              (605874929677455971777507473545933435237789999873190588294823980089162158457966335754240, 189885479915677187896581478471263240173450450407106586161257357373145906297405101910010364860313599289504440637663344566009385767566419277639824987795820781587617442985151801337672402836054552859837439041730327010236596498493739907491105376147836663237928838100587775963790328699662004076510904140655396474669401604312731585008705676373687673803627477558835854202071586291421555109838944729141821442983482745666255581631277184386371037965985646782498636685782473130103524928243278376886433818704181064005614803305796580068327415101469365057537641432123056152525882785880450861327590915955857617021244632566636241256623047049523669537178945698943973547213441140630589651869069605758237008925200338098421390204428215465007759378560030110575444891612113131168262745045719642875681905430296559311664155098985407996268203980149830079863434137393359202951307803649001137675760288959998500827587028338347909588982633401924379486730998558703317992412873053546568241837589677541087750218378336057924530647677253176579807614111475357572013307719889578784350972839001418260374560195187454499287218213649816723766843314499692118356019815294709443080143688643731060542267276810723620345075544885851654496249113532355482832975254029985242866291429439003465139683302709055112335879492401251885779631573250314872552807546653829233630741767146890590441972892170867675360254786679858318028981368474868946164295731205753930587015858170246809406785259000168329133656592111193256809336339364958246901147248468928355365576041931768651122766597147123466647753401695152374970499692574008939575868143725869433831997603635349917963189131985493307707629290536015314026971817189978489805111153122742417614056907232693703938574101693884534554704550703964893105355354978424176209259908329681485573333926346159402006323476578852269759579973207903357592970764490265562303869382320789141066644702191957272934434415737124328228608286543313457790411580635515154490579375964594693415472909177245186075644031408724415267471296693222735626283568410241047564576598091521718284065414812979409100949287135013631006211986762534092061752005063281636617401683841820990548078809311831751604758126546439981627057367406709920156234399525650329643333551024888216940767952207655755230582467287198414913508479211346340746964814948910843649104795913446382708499694354474472698286068065101715472052143183332362617427400002483130680342262724751757394299706279321201017075691563846535767077186138870476122017546252738445517123838214785281927970225728875627988720350706085506947673526118612147861234990499644516108948499912960164056505542626909034590519741064050856813298820161610900290732783551260681549719787110596191187609715614275261779651590567203504952761296748703288226845748787665368906048431089450651146532034828712642886889471402091031965012350437332262188343671612995339783967866974725747414601308280667160848791867233002046361681245164771224661952054623852184946125887326849250327600609710924564216942329113247999668484565504455698410112566970749444159655917741304933154618395503030965178658927015770513745864151116875114933046909829435318147799057898584106010496308854009137797945181375836291878352259879252432044910363345000684387509259200309612683537741860179619366686182885794444538053177198730163336532105541798726149598737241591958193659174711963585310990180721228266881813315764065616732546846569711122162959982036305210008661005919503798464425684062147014774190901204489495177384409366909815949461412330151632475199231268621175265346052348750768595315959204276334367666875839229395620579426578396750903971515305230493699339265499303687334811990843278634344794986846979732411687335544086470133029814468473954927850844575669026630938885998042658270333312315157592835579612936494326847295439981589307935125407313520908462874986042054144313965733528988425656455904591580005708857344)
            else
              (5323464033581519242274524631022795909061747860725645410547706876029680023157045785978286086882983936, 82074797303909487180850988510512417049111704122854882897754446992426212376686444931400332629683150099658990076726600002661165209540059360779225697266599216376136136513631042166646103553426535004402094765146973156774908180907783294760248940629186177427021009559673179733858561197516617326258238401445118284412800383418109984781278004063401558856580537158488996532150128812918892538834591506858989914878207143813589576241377607095094835275021401059317863500548050217915888943602768037851498675003259236866252883904601909435270273567803764352454665924938570556709254768405224840195572521886507928255748595611148352624037159394088880097536862700706914294212066739093730940339897359837542569637350147023909432628952789088252889531575473283677333777016698107892565614498126163815585560892550638772785524335632536676942047763429038412663886531956615581730855200582559814495087825712791277498074092566138305914204843715395516826496182100705109085419216762581609997338679197448487221955424472298933016698365130296020988505036443878510376437596293993111820250425829443155281377934270942953192349086356377027203559966927826557409313827145297666169908162757467721299009396134514070861789251373710264720060653322439194453724916203984382104284893077756887218778901811139898639703273019450863611847831190022056989466468423329333781081314847131756651687434341879338597790005884948516713312662999179120363387321471085700688552956050391656496367208018095572839415653819274968852854306507489703676957336008858877540994811234107791043625810117532962699570229059599832193597311979864774314810287058210058349272015243852329372929480124933795464772413308727064353237025910733111594194449183277080439250171500077968349396799829290933172940847031527993516011924341561919271324206563344873335409136239675908813879031237814800280671219394403106039173449467498885505006579792291080319581673513017189981096971883888620431661716246582458415416395889695803756855823951963383335314436827150015970758951825714930548279497799750176467992474711864704479012999032474140228160011711273936740900494373270268963013760991988738477968421207960741496348762512366088792308966112610266870660630566419460020380761023036739804757455252660444834200073961750010972309861895874116153747204446513318081289488229273932244737013949761434475615825193439986515935990250053354374616914517400099781359472196866446061052010578010571937412744345894508114800046471297765677671055047650714913501651034031324842692207952619402559160764429423686762391469197141525447095013371378677715240308889107070055281308276771269609436505844415334662025991827477128539177280144265284993417257943433243404149506732531282035509509341860450816664987007481700949327009387062683417442893172442412392474859035568666508562621018557131093935037401027511869568816390194334429637353234654756210622171345903898118510756619181493635980313443069548994503073803570718101138811187481099189854574945291418949181641071820385329752457088110345908521469181640732239724141292093858309754806347179795041119366149782990977657371278882420015331137668959547131283804603296120085044287241726356110179387252570728625530479127019040547022287532093163773445885947373715731685492217942763439843830599833118414087886984387141620264915809343358037298641884055155986357134609849294484224508316388528639857985635285972693203617755616321761849422986088140534574518595234129972883435850854418253650966003365801824950001300512808593144637652013164699962921270104984001614644302084639127946135229073679445749914709036172249920404560757365340702136329121222762603368705112032072197853544942019852678541155106327174014237151506558526266173474241441279913457410810855590858020354510924796036955003663000808267316993402368512629049747450319227582083847098239675977649852622961546535327376031801194904599193846254076999802606718930327425420957144300260088526807336172335935120653162853768137249789298105935483079302016906783870338255237832825985230143349282149595290525703071912016772522325581974690362630495410721353009306829829982061753646047184180914156958009336096785484819186282349352517119535838702620337516098939381302416259781885229094063098198718443343106980765866428078654828609368129225692137032712345539873005493738979117970681116757800477740477972480)
      else
        if y<12 then
          if y<10 then
            if y<9 then
              (44416123797980961658433619460536790774501611087531826554666808805159892947743281283186756772749118526036732149760, 2154382498885553356895327202968737242136288003327251565008352148537349035444780343581545154199862202025556753704171551497432058733223668151978042611145889755967808796764556375312900068196442659919536538852927161462206632684757731242407676954853550901801448482200348816795170950266234307715074605409184121661850306126065515800791392806330911751058939929232804302241846861218439385884536859522329287892210057885304526885419650444481604288824520841816452164547290170202264369506800747221952068104150799947546758398102725068347721844024872753515798142236054306534568923618691242963013393980584175682326054236792805872979231767278062717266732206240296489663774154923199539057957588870205799850349235358480640351328941550014478722680092251675365072123912250387856708480429558839646514994038080148644707384707552775058949099482238625976723528808800758378880616286976040039604557751717176195604409788696860882037425787042555964880562284604420449441177026155128161572533253430686600647109831510903718969267717447804606387153021884751837384296151043575498791104915685683029718863893650086470045173104857635448220093956955016538476613688526491790239015584651056868529471218945927683249682300444374376854872840467588445164174211577695714437874900360445118806361208212966016678747513571187728266806648467444193337571654106272611855750662146594719834665476173312713434091418470479862801888551472217588924611397371699882012801821601324159307291810643088741243680484308749548625622315020955941730748291858838781494930647668273839877311568303233330718001929666754073964813108377648672265499632279838681543299762456338535723155266642716104142446928490097074498898743807901034419581827807845987197952291783148755552237120227412010149270275230568064251931766037271616607696725238527302476313618934254793146930713665332366314624313697007926477999879669737220744421793734365905993404323109978049532509925423590737499414544573259132983864778464589711078587508871918906326913402320125151597776627758933859477036129034072376510209616983356884382002446744381639119893901354093335083824315755308628249364681348754996396691120303984569113669766018833530375816590948853132308114532091608168975236609770854570827106597822566330601274741368224062672214815809596554042429252128148340360292372236642197116582162129596374548810363790951041954923363823852256442011760592755950442524691569547828940888106163260031717299269572360339158799406456537224274711524205250788911401104465707459069997530874186338116439071762347777201107164966165704162068560995047938017636288220613199303656765324946502428111940737459456489168567593737069621680808460329431111683086835320721844516989829730100427589623863819126834203314359599105614215692097280921076880210004861494930026407983529103978725943418949432692107880336351404843825485720277772767004220612562417953754298067459302225022813667508929101718018485209105377986800898984351182412158274925861996651116930711205576100700797111180284610825006009695716759962740276696958947173824071858750247779457067724514460975441200693914695096861607555932003420360621458109548699152436866258352823379264157504117681052908778461306074326445311591266400351882985028519239294633295055430886975440526383079111056709018211320353655205437143771821266378863571190233167287604008688344486130595448675629154805807701848419830219534802985462605439209609476555079413723079501595527994957321284118666899869555080386046973123589736775912803399671708415390232282717121027767116398129179869787781680038256602140291498527012649294812178748861035230471390658851653921462016172146841439466825357762442285578274846641108168514894198538861474118389043395886635858816681064148486734529641892671019111180079634055288261662556498899423360694118439328357023315577020243828053390821345350087365105468382999817956950916117571780770754044196897675657001141764413551669199280687459440265683559443653292769910602319675038311711221943288028542956373210431167355117186093926428989483041651726262899714885028879171643215312220963875742910144739089825962496728037845872448328233171723397633777316083774675347402621730215746762920543115121083802427614339291139614624598242950806697558461878353743936145287986620712393370823061746978664651548259636772832428624833930086967893665505371660314325576481891144237520118759784445261896569823648210019919963204509607742563378741072873583962237018330348468948536215117402474213444927130183817871213874224986075116372117517925200117502936947032385767048795268904502368057453926625230793606551380247063233311453235967464139609094624590190237677686030744969066179821734317468432409296896)
            else
              (390192978515027400627449960896722018853187940469072413276255791921091482251603947964924923680730402920517541310839511525752832, 742070097820306974714930078458679632297878484508661245836671813472522421914517796297911613600770591885997033086004975210265686019998899721858810480312638031881373798175877969504301606633422413980187056859215284944992843773672361122170047025317703382298196243037532390473369898542239368723286508520165547225631285846582277111116710356199150644294269373619731571144408039125458246067473689423547698773628999782372042165963194864196241493747284757606533675529541893060960770377531962607276881969974015548793603699815433789042551225297460613475681631468635697698713416523297669255072175146825557785358382234467672512734767083024442810470991778139045966846002150028967086418179202044789493520131752344358085566453219121233202057925832528993337122481387438318577381011092762391457960692921423083607821669258217498592931936198056815172972304182428414403694396780859654824050575250830647177189890615607357949644722653438763193736683590475483663496111110786497052722374801237723871106671944044997654595688011440022806788092522066180365165968655622648461738580423422982846347329032072817476750620702137732034685835718400470706354056892173366162094679865476440785924932584210268928675455427383856753269877424691018792313538861728905407411477637115114575091172781896668113616586006271806290778431273040611835764056943950508221843904261780569330186697522541474566860254914274624502852581542229608865253055286305325020526853542307081583403041953125985781371126323428982178303541578466674554180014045326724006181604116628842162230063788772370428437514776629661052986954759013847561725780509647285608027890029192787123109906605072180420151000666768938783474566555948395977300094881194489341366982966417958255187748108930488012489480437131201609542431087282413060986691445490057717557978447085945539615238046835755316931787814955001091767073861484624597387017620684962449283207913050189588579271905091018780881111702695714573281537346541380655210394013244157111062190101630481190187778636178420286841290341867634310144289274553729966990707978326981083119822330377290140411135047556143281689313343836025983500171713107676410395378153762571725581345546741093152637504523810918867381601555647694113212842015066212960964830394990083421185094479604473933423389925682783213876566833179970976371272642579493459496584639766733949170795903598306041014905937371504068674325398835431149896048773087129557558582049479462615518249523439853123121536893838818937276997348309135213099871008444249582992705974822323460220451620904165633732766324958677079814090388850027695676325134790793448984658144773156268453342518255807834439489312129927337054031587297514393258579492707704389589091674903832481545676388307001747503513198268142498180402855609412684579800222926063593685645191379596262060460030020315142777547180297130919732561687296983011271372499746557501692444459047450903702895392901019804185448144012553747489774168669395718168305176187357610262027119928371150938726055458016769678300283071103983421721161155935835450866508508199684035707722550364980881479172480721912393766721212937879726817268290605542190693161511651198645525718706823492951738826560613630984050187979032624534599440651476274101323522709587867273684655298191410757045797578854235532825872791648279932353982859997969486785019820894017277575654474000083987536092322896960180461786825866350375161667389069593281884184101213335322951080380172260195141487593071256206861683573599148455544244285748180287685661502123384092443033235605256558085916707119644423267607877812209632266649919541685746394808237327207744945154057314264332656682817509172041895175560773649890430225287476947175438773743872105711146453561741737263286580943701599955634398664775026092687499598478743594883454629161227656586436737504685162960771443650558986621778857963343190008406002498801368346174744166328363907475383444275482448114638771217422622227217823825767638531436329049115803816655458523196469047172662107610990987437906174086769145657266520385876432423264864914516576072877772818776122306056860159458223951377453563966245653395990351422645971210074503790737479803165041529896142379019596831624752976775044595675277671724130651668013894603176918871633914340213372516578624523410139529797356658886865470013004049179165013481523435064178707507448465752935610214786613619295985758072008357582055247886523631175072809518739758683558433970006616373272084716885763870647737534069762975121346266097201589982893455594329153002777394852258734151014861730688142934986245853948564529439357125677087215780266042635895003287629300644177633793714842669177822971901335689789852696573085196779282049438134711121307666606736963526856292334815608848885960126003801756447943127314449079794570063327151340593679439421858351620683119744819419691291216223331781430215133017641460517130866478853302289368040080649377588762988829837442104161660122003527509645946811928737331902573981696719942042864326738890341514365980403194558560375637545726128249144602525696)
          else
            if y<11 then
              (3432539791801615451668460840728254869910764497627869450388035289324220425471396207948688029362979483181998391916995088845878373320607924224, 9394051370086902408828122022973002340254639633726598659461270730348724025946567539082727774943798610709775037528379279863465796249393247852967815083881796703338208861284444128545484466931760546982473918317792028507827941117160497798420372870230889684828036290480044077004059911378103493914579575477876509448748306715356415429294409768034685685474238544263355471856485600956745352136829743298565959182666387116988093205027288209042761276053317175086782580350407723329022298002730819064316270257007581647515392797701343798669316123387204000119097486553939092943084797729204832238215464458277449363970415133277713961089871373877981021200117486202191963156539039288408993768902458564584248984671976242494198310084594347845138875616485061507313226659962484857940909795562176999839186929621775025304514797300902741642156636524800863661448624520804634889271433492121751548931273600069834811211178373728454970705858298874535950731851194623389432267317669666156362042324078639274993736737025635736748142133652838167685829967932970170913970675737921803768034382868849898443290460574861171166596103552935949185442011997080965230390982528890096931953005210911471506328952453448781905641725459659922837423454659757308321826454511172917103125869974102712126683492217547598702157386871248183750272233731670506236234917624831763253737340141426956928058450317188767524984829073333579219462239997932409597959094781047642530304822050757566845984248675760825569327899660610211825011813799085566667750185975912607000099884507184615049563205933577833840359976816182933072583856565050986099011956749055351228520964791729602880670721751007520576922200988543574851987679833362855323136798043662686874309318897702255918485984179612181261292411273548490448412776625488968870477651771369983913403167056881874501636125275740349361398156544080950818969922299315643391268990342166333479177235691049370829738536348898557485770162350006666144800276159931052428391176598157791532618029010814763140040442155639151088534358211673609345420836102960352411449074741083727068277080822125381234268999205507378433351315261768789236501491678784064099251885708422024789469891788396477058432872531132620307684853116385938872718798900582953595450162043716483347159192588104078203055399549760466808057283958062567319051798244267400804975085030863989080529527036465994748041188623481320107718832035096979832373948973875193205501693476587209366409902391021171179283213278875885548478303478833061149361088521020893493373252371381280983003476259896591537424860702598958505786267298084538840661208799303519162176727930822609831132895965719780909040079912701911841758196906185400869138535622291496368391425954928698535502822459159378103061049844941164615515613191875435428890396906015889037726224068763694711841973681199534617804646301927733404307211703914882671655216399428565825291391033729771079438484507667484607322453922780470618895546130882289741985195904744369110178735902689044750602419937133012854240233727766727117152338954254265447337483289361575841941647322686156598361440195060901466862739629914954653433761378442598407694371572428653837994549559054048416019778321076353244666477380813748041564391822078521703395808261371783585410146550630014595676388349546301138492564584866808081719118069653450944137885981844934483232576438380064845796047236683224931828889908886324710844451449312796996096061601301304353615128670090379469561798282739078454780485355795718523896390516611140038359326440980147287004657120267081225814898457579603943604342007642959491121480734438694827999808657317186460821004473225908989028883680471344325458469811949053884332186002403239591795279859379132082410722848524530798470080259368521595058051498736103326466602859122357210055384974444128080087657973796276330702162695380194090261842090800999359939740605248408982363363136083489410158971325347821797626666445554600557893552479423954372713390730139509125610433892511711135325371151339371564450435355054058590643861343280192708407209662882763878454602556431158766822196669800990957413679713986845606742829984298736570407885492262605327945167255552108978531728457814432573952950995950315518819280646936967426406336119815907594668223287600422729615850386425004515214606179672117114760859482068667656179093896187147713929048277608519267215790739690239759021629240228155812755661508968521625960220911661836143419212324054048635053274389690287469715038286770486454556531136482350601151198532368727909011388719846774505128130567036258374600929955880993501835583621266109041875624343543571509115877060620308695716177005725092681663986605598890306220290157971692308409498634662151965570212544883115632027446918993098463661094316779472569472066669137333655230187457675864370038464424722608717316353380208861473495989497214775926087624666215495997670772204883419548892920462766726643452332258153207281716375363997611096776072676496250141069389334705081488143766962037261844894997655425181536619380848275440406951117852824683552750677298783400899440902282924593654802075151164296699365103746526805618301297039992184099733663457843930530345785691080501231758289664409207992956448910479480738994371669863538088146457442188296706731515497105671753711374512422335476921673490396753790302865496275596370509824)
            else
              (16840658468773299051042687848316127965309036372975940064438645495191260965640815764687446275261828485495423150084832689956140353927455742442888375433166848, 2227585458638511766367283957933287125392690848670691701071653331621308553595036569147859823802769962416548247807196031159020031911053744283107076119736047281594726452842258526266169968575480370544421930151909984862093514380886236627014864731233214221932305968672620417837821778904245586710119472011639307383850977083390267713796765579539276073973840261099545024628656079977864826909159224208036163913781422977317047981654637894447250656966743564880953194795933963387792012370711207056077202976948416426828539006477596968658505258773928994637250394324268544242900365107331891586491717296670841405824135015530241580329606685933423204146449868841309498637922371712775183571344975229031726761320272835074912571954094466611095360433920430352165336021649225815424095401688848934412606825379629415812074950548240460745014912670206838145856775341431356244649317133483581107204214790037008048139126194448755025829326877990758834871984814197149830638675002966192139701481485695960903927894049339498862684698923416867437253810849838005309721961705221446085830146648277535545657342318788475225764206730046145259456693197956319210604994551100942882378989642053699010236202470429589060658702921725526892041020520774482791704066104195028422970785265347922616289777210488113512677534075042905627091987427606060434648912098758883590949514161855672835167779713214821582850221863239683714209756405068861934129363953173284367805953413222085496634169751302022307575516501962268347635708078058717733508552397407378862596847244289021245446005654026772802203181817514166122022712158382351860890071697779387121419537686051580908587966927354870304814124761710722689249919689948935121974394667803965858310923751735626169967526248235503003479357423691208578741790058025856420355075495642611329769020241712613695976754826783440583822282196164409264633515755276845838372430693542622413214313034068666529410269238341532393551273135046445147966712204510816478793139140472965896833157131322289785618656701277090391341662251582406456512946964636987371538900728410169712522670701906519860070189180647354218817269039468241328372472474682421626330267782879057137374124594160083294508832460115102474405901155082502724087897383424372554139695967551077707876898578553110346667407840010060032446506656978524502506081489504599475458275057005296685538871315940306122662116320673525985345846078527190944474541752794635144203894908633401526444779559894686825588746176807438365042698900042072710113953458128504356709917355505460135258648572502796956295427895665544289583273573819071603596361697404347610023169245866810341483852459758964866733183444628476437645438771357967179647899150973026565848555998883608146019667032683927980834041257214579854565286403989798350851371162206148171470868236555223850427359573756716462289247976867806833593386810494897901442051375788959177145092115216354311924258636151600951653636077154793269497239667251361166528185073017796112581975426901908581394095170263946522839424767247323977095669111144770287328801288923509276174690277444128940077507781465075197952045858998684426228358284710632840631682854553858261511698239490671767800240509706462690727438564793716572264162808529403099995990862898449141126433966911255587720798187353227830131522331158134555054094870543604895951946999334240597697503201658330774647262234455758255083079793009190659520821774733915778941937619640357543159716599947040867646480802978445751733388007702833190026191585682056129418819210046723392259971974605061177537880757389346881334710315547421580708904457957910053108384959391429630789611338778225804272132600257841601682105647241969593337961323775418119872469427508696712718978249730230819007504493630659836079179995678171893510800869855129432402586823496626504594887345231445721063049838167644788224318455896980151126007627641724319926413193270176229957158653488739166422235276552039809353317476488854208199761570234489165232412822000159201225177664481477749606036456697362168642886875190083504876214623753600659710258130834114778740177502829831086709079609061963104188468974621319187009722869220170820752331596338471905745263429562622233933240080320155679564895081322068509287898126311220454483839129377261166475940213983388039736887065875345314437769412579363992738131110466098834944875026233471288537639432630559155714052956652523159696179725695590805030835960955626020793162883786630557875785506930734617882482152156449405243306227989716242480776046565123427640551866872449898236026213820123450717232343080253673897180583109623761031674935571757764135127773473322562712378755346035701460691076859338206496712648084703984171593978092746844381789015299431812938537271526414542117378791311839914639720463382103042958324785583028790426488568423080015976670436389756323762157341371258963041057727656649274325927104339263810408022229622797578495107951307485635748514727525723672061177475035628728293898173839084905177161818005922658164960689957465193805846139477728780982049517897043100193520585815737530846227612774182105507888397613811914594690782326545044122901441023122366826026186916526407302798317529443945027167454733071802112330738116412033797503663440283249359987464905004410806085090478239013478414589237861311366568401036497185261373401618086664321622098407999455565569259633992036181803161222938010377290374415745968814803196586964426797983559739119913496844286889675432742578047185832790875349566737361776144347240650540441628618933459451701248759572309601828598610882753709716120405895551512900842785990153893928182616810759242585319562356088667357684499927669326212254581554937856)
        else
          if y<14 then
            if y<13 then
              (236598555182518915279785478612607058853455230502233093505032040888407148469785150198056978850525315535043707591087713981069035611280538946854906259243668749884014460928, 2067439491011346931038816085383742657534111281516189346295838950522622320098153564188540437139939357589044094214990057955952074583933480040021318069715174393930347974740781775433502506224037572942851590455227137682785062212867921416571287373202244684182647534459320709899649444857962008305321001834563110950758194055165362735342716278972827414985484594161816148404593680812418881595930080024606032880022121056665876006969491116118607870043636898005155743643890409589452940517631391964397375411739003792969818300140392040531320765025543033832162945784451693539192545902923278696916004209005817254051255275853586245874568073078209028693610849910941934169094674427143598339855224356476865815091218818582115731582474461978130804312930847457747107223138577854223311913750934508181061113005771880043162492425401174817292063753110972783204990365792399860106052061751139958677131000207043163716439927338856123224718057555596671067709261413801427508097160916556878372612620005051644498175497889370971104838141792740207782967171187454299202998463303223197371799674951735353320247033924652673500948068249670720348395117857547370814514779717276914275895644740030264216537095223255092113252197977847163863937876220543723573013779669941973049442435811498575890265476848612930184762797252232564998854421428547540267321891673444582441012071272524019112896738148747037488175182546184932978288929271449659253890199007611824068265139086982368701422593269909935321974470422385738344428192430239617086826479369888427484045222283906491392339520712212814463578710487662327272818993403535167378934092721806097618054122524147778412877583192059531204895940683205584179795122999465213342633851170520272704753961432728321492795632301893545570320821372622486561351863906771246998590885706353137646622719974937039652887293385173141935248394649635745227295490336911383753982723349215280717858323904235287096380381971912151975925563735400027539373403056235432614551304978754518518909661499903966226469103075321637314822886647385961810434367996144830612860878477317297720144963779359155415042155228314378406792761886975710890732823940426776091100220249255746131822754485389122093659867108516750194403940426600432632234153895797510836731977953057089822867763616583720820459206934865250849872029519289899108579272193790693902482267399365635560438159534343149977754308410523459350468809921506850370028678802486319458830318473465767999886285917733000464598134894315921436653541808734524076832742245646615458106859433981734479465317781936832181498571554602014945163028378344761326264184481466820020445499598098813807596887896142312585946691987740657651026498166452534468760558052087263347308676388566624471754156484345104399870854864699587314633466414605589805813528710666575647214852684382686856359983607350420714223561174638988360359697385132311371985253977868249223252228437041822005730932091843892331052573086420482787129776535758667704060221815568901569093422546148881683847615250664327355115765027597317137543805714139002132137943549716381163037255422566028164152809789066824950736217507458619894176325076921381306798492810829247934985997401920145152581761493307445209748614767399365149056622049107921385349265115801406382363710029195400601111926546252868012299964551271843296014558024932746597675308874699508319764159727040370512137931736470610039389259120027908537325337941378404718789261218340376550533018004458136016515398390155329071446488841193427104649697593823707163134227754603289949957968143125033243475591667724680883186552297155828213121277320507662174101734234612968893997381581054659274901960767094685133726897272383182104926294594324090308512416521609737896909098242039839849415496467398159603032089374752269849639991511993584769118941885682403825956631362953504442007391808585480969657174798376880200843355121113557698347868484949334606701834085184324669676083318934239397112341387854399046139771085591356104187703065033384083108354300111351345137148844815578773149670644110536714336894750408562209218058435691965591718985940938226883604150605834886594469311227357547423253137033143863209566231263688408138373459079090208992160239694899502580703756004043145402566389426457411083146623906796464962066024883046043860941748701750149756217664534826524016353533142221284556988385987574458311756612630403040927583669560560874151754813356783157148668119715227781385868081842837456297834977614676757305853467725199368391578365705781222890741103776607540900698205841995625703613722869820638069628421133387903184291576970492641151040132558808876962172247096541489670784864318444797051659849854665738529088880432635560907263512067556148023635707291928648270391089288011846485866464430787693980795850716321379386499032424394616242926436044334022093695633006366323550361026942953094119397706098353725220178403080880740480863859361591202244923324170584065975810710629853525894773834292499866804991903504306201483451681635169498728530331854509247154554728855857683179483534229475948905451908214182193033840787910130263100522881439384657734557183459641498843848580645657923442529038589727466847382079478502608444099137199191427636060702560826246633198241960343066444135616993457382033091601753176147489432745807727195920705137909452851621208041255621082462272746131511047652307727570195731389274478951243656426106846168681709524200266895301723548249419469402862725399421417804232429299021076147288191856527279707147154373934941284465072300777726286101089183042756057204269921621836127401504518384937183447325465215022269213893173488037643512115097034847045953775200171182070351660100157062550452097088334287263430582567428352875606606012477193317319766634247692307764224783926181937845252301355282803817882455486754756551876278086283242632920076437053774441914553747622668045873483936036895136746433131068397112544945275817038260218075349356937400053299526347280917060859452524512497056654502526323842166518924231835648)
            else
              (524947683358642715329313448786735138844714362259125381272573994406608320831027866768319685219362447952721605128413592790390690994200425608495487315864181475811430090440969298640896, 74900791429205133224229951008085811811520877083675148882096373595930343128536703554179089091507354229021496729184322724884298955380943209618675006164196542759304484225572086020414199554367152297711435922568444848377285575565824858592008401864355408373087883742204146483601566767558909177295971481509891742895960605475826661086533831312656323813467711631984569437658922811439709568387220366188403091045403312535978484103375976107390167321479807520516814226919404897152297293677610738532498529256245350613225251703057902333068825282690705429461675332026721019021458533654740730735031335515647324631212593726982541382767666437224924755061972569515110203440179031329756081839850556114107592228781007046839378574171495708785691608057299022813902711857102046697024317928562400536232390047972174239983486482829751661710044204441292712237230030360525992685916128233472257583886064954609964013023711580127401849917119856959487312281703576095079842327318128356927529386757529930332195662196477126108054940014306189424847012058727970364403991051854936288126372154203462847679151008368872439190860038839574137600764912738550284385810169663177477498010713249113468060285593822118157837806087079241260113197007344006668055801621181665910555052603294023170169918013244182438101444711602368150937389643358022343241070526160874976023776719294066546389076020407271744707818747813788821349746952876350657775491696883023119902429398978782589796711289726370779912913396805521412779267207525470978968177395282485585283709416171668907169649552612778074540676668472808465147478733275118783256855017285458933925248248127928063579788827424977677812890589288593215136721045280668429156981588920607847395946767365953675729069182932865808952580767876624672700213665061320067880939672639129145592176278022415846256544740764408438169758596349094711927689893394672978937145376207911175104724983463462565450212330092074339918183004479153883888457744370692013486212096812566512061607325709625236756915842795150717815891945806594089013642363742488315563193926877489106215988413531871381380350472462577151190299852319863242803599914056932864511318347915527671020405626977485981086832662655362352135461099436116836617477668262378683949043202434829287409010035406032488909669804592058884180202622838963761973462467971147286903941616051604510976641761273031738474406524078464564576672444871555988828324468241375527115030669838171454756580722370390750509157444540369435371344872386485204393584780510674343066082397620413467130594780479473262630172291930945250898781673754764049742001867062024125691569708733424202415622189204159574796886456443769635939957088960016957149026845165789409553448030184126159704571927319645806964122247142850409506687032890923701733771000926285968064956344974420206643577155835088128830233802695565226512818661718143946593702391728458561957051482024920936885488199028803044076762805316261949671644652873430186721792423976809280600264017020086838624470135012290019389384224366464164296474799372616686407621423106161832675946216654738302288261043101360620501751693375377854297092988016974126591664950350178351139818936530410789741621668120457303356744816253034348088235740072523923532503118614829008698446459328807952186856099631351736403066273720846245531833359621497835858609826327112886608980930796345729157173659124220162064151598959016829510297993128033842202762215499663493425334586492426550917801518857628804311038143402990491696419178653097515171522421282981619279812436163662999218951517183330308151401611123668465244732814377176630544179597919715911534513870143613330345404824731794178603684372227814026095454884231038444752229659356701261160884026443656830003323786392431596819501145293646913105527095487991815425291155574970264676713684879150639796303973098061177586206004472081894873676474803747611094866569763551562150743497037072159734196326760645463881975046151960036065910504939676888060772974493322796184678402850692460671433801702198479174692360951174195101680816522952385452377431102372866316933924414267048996568811448287763630983881050724641853276187951889202712763470997158887515774815866732502412182998933941878133415710807345834607553124252077272548829409017208683505590494250867969793027891197233602131646017676880719709900197394635153020219623327662603941323181214835771540950481802128919978474074920557469123631916695184804029748596086245282975620110631192747864987380527132826857040788733146648875015051449093536110169639604292111824344933618887805605700379950358902994633060733203327091373776342872072482186233968604049328433262385981844175832791394470199128816962197008854465585082756591663922623889446532267501550628627163576834751172095878916594115196958306712956630972263118701396661922311891847649394009975783028388009842161036083228825776680170914101270854019887143041724562718678795762507684123479016433847934606114559653753065175177131064374462105542025365741602550670102258511565011832431124673095542673225271475076734761984967796615869314895144134896771355960676329224544435537394316860771193519625937507843444925005056075616098962330756855800063434950963847403821962401843275325699401561920305522315662824217171644684981092495412173712034348569472108581933185234743348144443458104262950781482684216785097182770770383278518883601940657715592480270251879256257485453465441993402103451631427400622716918251047989333526225873772641549677205179097981209401070385973705259045610122819795037401873540824937669313470226419666788849660684357148773735043849001229155732205998396501834563793991025021300887130971422262058913913211557956279972301656452443217366584741743323086083109225769108297725246401959017695116516638884234495357952429760991545933153093073806924885015329434415139170929571376909039970757574833366410184601738141556463194176024622426394710150734978579785970199495597473800590973604101631813772837875420577471394883657892156562624278491181646919175171975780552304058751093078942049017653195087131875973479765726045989583182262927805934543522698102183761760489494193704005639488817867408755256972095072433374220726395884107080496269584695471714515247976313784351850198038294269828831262187774210931029004267129875453706240)
          else
            if y<15 then
              (18305917877431840069015681617461266346901479409176639912309106502248498271480038461136590313954798499329732275211877549630679366854847717738872338371383382936061229424978331087471941164017909760, 21491335961814736575058820541244497772909846133404520352911859441567096181111742726125672166239472995442688078834511397903935411507255464008657896111766667781519935697427183489596514561932096310756147825723291454239885833020104205319956706710562870097081371618406818985453451281531413589612269502508877797403261965843304823296312440316069763701816178002526622622081467301907039186523940674693832801174677206397238496742231652321253197242464465204445761054228108212284566922934163412473567647910575801736143059328872766091125293684572952842675580574127452451817589806981891349434189937929402626570477080175494853295042518355188956814487814223370058499721102232837643813676229475868268961896621128640788984368242965390665226297323986716198871084889539880669412358034874018086445398981998094466729510850682270918671606679941839431331274343033880074129977619683979088209911594715501999180887890889514480422301859657921444445350912780000121279637766260425660945156403616200164137617033349869666705039145278141202173211870047251585081516071723534650393044462521996736788269285828394636620729372142986188592210389359872127005315254033948218817550741897776327487044130902436045744938634480292654928213586927820168418187509624238012509532037611826274157491424478084030461789795273207574206661231593747659140658400784951456160486927287499737524512719261056730992779725067496363124174920916406879261331552179699215806959716674527345682191289243565553133643488627593521876981378337494948806649022527416880776425054566594786656740130534009546463455480596877027470552048271835684397900258937359099002329246806228559613232349708140857257663067779572652655032106603244779703811634958294144262661528420714993431745465255307976227392219482326374036861735871718960726230569650342148089407962968952765002012468185925589330970715527483116930263983036541222453008310630903798901220386200307784597456887869400793895740124747761332145994594355260361496223764136515641664750210202435399253279831112482246185143659728529119854981738620536493350437684550331928772603977920666050362372641117541802915671000285677975276629110396993551573730341853432847746230660094088722787849438697507782944163451734309139792129996339828603873770877687857443115370283030344839798240126023533664727296182400680863172647324772894667425310738897605638413714235086172156726296955128191077931722236881251088050750938546921269622360688968784278474412750347403286054964259906900799858614283351894368913210437979984395650926402114811823772832547730137589459642625509540254134212928292210462314754770423253293677516967528330091300214323164142392660319706725466507762396677719838879419615487858213891259642080679589141165835483602159520696076105820386638588573732550205549804266082443458386854124057514602079969989359918558596372603738826349175086417497293341420535557847536107161455149211575762688055300138713676006961995808259296772944637309707971439691279622621652231167883751894604497560434767141193071053695894078909626875634357571221057182080155492387132672035730186088645979381739122976518106908632097689305057725831727567798361316996357173136049160302980957937001723971879748079114350437039799512058088022982406004673066054115754736147026502011221685727219738902733571387891550847322800857320571176201602430734190177262119700925750395753848869090782183097897113333457807118159530309461781437788354451951248893605597733716201178724507900914074995547127394558357207818143933390438813872838008781140252913415787502823257026170796374725635568665751776561374826812096895221512281598907622873500212405606136806105611390760633458994212543367183132916064811137199069574068454746527526219270125884618354091808082966193143244258225183366006942457821414832201361759705788529427377130502368413671674042528268590191783476468414813614025910861771013857914014428395595043465622055330640591679793770636933671733732588546774294616171325032939886233233287695948634041430078945255116984777335102350714188289842722948036597165135911499515848447131745346064748911961485380097361221843360596716651698050507551802916363358931724307704706613989542859351319619305408053688236904193384135474563052326683313682471756151422006395791662471575949315844457621210654070847188584369199162394346600122719738160013700649763273903770161766993379072410772011019727185938199053789761023576573300217907449669179552817526912335216720658881424640051986188949439632922423805858480082535289759789314971325422982427368192969393485271723617406017479803997635064512890132400608505472178990314085287439325050702182326807865322174258969796802297411889048507211854704883787094340632270749569448761056113850225137412838107404084409600896929157745109659887302827437632990433849304308518678075548072238207134684481056676455912353200021828170386467673860367938124633235287187874199798640420553659986617655434050479007546672540999509219437663469338955884657939968815938154284221248257761329626430337228330447874613007244961596078292465145822719565476278440748371525813117246564240072140657684258300398069580131866476603078227161834958821299728218672610411350498014598279073284030275472961946030641451316460230577764218701760525419051358996136214238796085300962520783358261404078654472913144428165637521198034304728604273133380172386208213330727113358529513776775558892239331251266564546862319473783160250598690919285751075563192900524120658354035327140385264682885021548652663957893621397482476049583921533427613061654374473855975252618829694264644407633958224963998863406829193723846613306531298149124367437035192309818958230146885814046861393255064728460577918855759822348531478603360004646075959384357369139021307252874737646529771033170587170332319477698245778489802866403664479288457744208121919187559149271106284556615073966751023744398161402925935503652322253080398137233708232487171090824627369026987648692671336303775737323545394997762635901935677155636121549660449077584859954947521160677494169618153306525842557037592461258474657269672952529135064116014974803177350626842379083937138605725985161668034227329261213067731543134171516004866236278660154709291496016646557755743367259638001797172500497676477011047107822080372218579850815510764319100526018749993120649515386182397846872010951742613838795587858557097538300560218555103280278747399664270954435597418844800259944355788520441409528727163165901349774111271136282409768207297225958837337248307000585647015824823459869882563391201186968762073057830163236903667911691438433056054827227216853780156060471852073772600494035515108876086895706112)
            else
              if y<16 then
                (161010701502052557797093816672117332882461648741448120731912745593997660054931344655464875138574960617542972047256572363301988963931857389722546670412640373012756822348812910206692575425544341052644529405952, 5320649424853851200307574382589101398522367767962792621441962778486039228921232479708959560365729845537570544973819668418693893090792082453632097684295604289044631145274636963236749747861916636307709298989168113559079472553571264974457673126371161929242843196892418245404170468357152487605787842904973172803360810268073117931872225925916758335296279765185889482547527914473865543787088572396022481782691725656399791184637627649365529959239392533121952506901890940443152637053254164329882893335388594334455642102879605868217257543141645869492766609281267452954222850955357773859144317305914766702028256946850057118647042373566172250078968220740028335298330964724995287447854960666341767446149042725132760961942687033979671668172742937734802408587534349064690287706970708055195133637202442740304442007370670066129343910343081515612865135091074784344675843749622718037458043225488812570275407367650976908354601073237328193414721494244713074784047228100992145543507638644672125575800173348014630647487885194995378311035304461080150858237816187336825694727573656325992727436328049432914223084161845538642356420295613305341316780386868603841523508417182249369507484057536015385719235544080609607911573590689550278760746717947466763587344196806151835592519272497057024384124503646249443012517377222240038098664812700338628688359283466123762282384499021680903821002020014212404667154156463600943391727533618750206466271887327051022610955974291182442792534043078415522597308231077890101968647309242375924052246095508273632684130766825290069374425390723159780105322975195275558002898377003126164634129032166206230301589372002933002927697734245462929370084296227357386751877168567078785356547404493832787806515795955865401477870898660340336925602048771314137764654954588789477954198651481006555845461293482740591332140109895840417966379139448186841466478412951212402950564281262115117808264099212183634366955861642921263448826304648401670255498876365349069223193192145077118699577383134253648680588155776064184846148516894045754175124777235896202033231602417076572959323404775777153081322757961893127835446104768770821373426742410272844698040867382254187302252194103139869611373596645823753407299649849040565460082011079360720984782696658565154757065147833334516889817751629274947239737446929362230779927083385571366634716989773288596499882432814764462941429896089845763521718922741520109360206567036238720533906907244395466575636407829006009388608983190216274094394532721291461750290262831849973973854877785552419949777565440242405812051104308094316792563621466088430813724528346347567928664250773764085805915856321588360008357833295621983907202026773357902731113180691939380362107130307981927237574667968215237189659606224732395438488810067133889421037330226042175530045603263535476312494649964785092238037832509210589596724502031546236943268892073098164237766848200123803195464350546722781273321739543481702187411032440117789734825307525633096127368110393663213109017103725326780146168932279309084138125416601656882658067253044498176298756841250232626429545155057292646258909498665848429407391603024979354987480116368818691208431957595896279847876331920414655690619575265113452272538528938999970738460781659496314382789795539618544796458566749901163377773129218951134774676706391595448884917975770642448749227435029037438296740930293020136175694401317855142197005157381298020781418657848256823263996198724366587627370421763662810427051426513079062088447952155868606354280234635714774447212726535025109817907971447013550358460772093428885571450469813595514987065742267689102464428128141994821260209768153745190424975659304429170975062913632219206806027552498998069017849588176269870825186103563548347465179778237897580696004388187957967243489824328562211724418332931511450702030460396257026429298725951124676578203859879766486342919349377299485821380704675799443479277608584580109646855178804164380742309042770307414739326715864671314040370807533582485381142089130150794171245655385346382245420969732556533030133180980259147605854982333117527413366891486392462801203287135780707772955704370599565058404229733244378129072201146824359457209202016030074426329861389469197345078681140677559657081021084848277489430551307366470177841612586583233820868630577567105461937012540871034206086080806890275407129603432101481245539728129218445558062444371853629085356964738450290089327754519933864529422104456155368197023909052657519132097247856452331283219090838815872360443004852573082995223278461033206520618621731686322652801437518659204177341756701523515435713623894613445559575919140055386430995935538695278462413017336493662435704614457757535370817685228867757477487890456979098991948548808784876499240563830475954043563842685028712102276354338245465958436361107594009537359492378329176904206217324169209935000293684688893807286170731369217697564333707538653341044092331254643538598838625253782737456193121196617133577358622452040431928120641513013971092400201117877678082454901182064468856578669483087931789661667347757159263157550886353622659044972050166588344900046920062113668228830589815060750079536271454602439375273125243037968712701169284864281628386792538901538924968338331126150430979552187122066737882570240929139407779606900056118434287321104193617275843911061242612821172029565308931335857417531504715564672614153662106248967361045839127295579523843506825474831350091319276711051283133075751605046429539542213737083044166690643095122173565860648396232174502305848634432807454782694323248096930926419380366364042955996411914303080117229044516654638726346214387386879783307741861845594998694615779232801412408375261085521469639844548141134944271256695246801037289767005765896592215503098237971253236411795738509494696938379156732569323195165973809891018287457699357388834812305667523690884000982601083473927710952912540686602516100788167274717224399261021215302145056258111680683716253385524548919153519327957580265946942727461378085213632836729228803974262563512259591226963774953065787318154839933369554352008142574568248719556353441516478517007688175581454569741942552299161028962901626856113847195034950064997895466410996074594881307108353642068348935321063800857206104666252743092026872952852603652515027971509150426198184932067027344230914181943942525225898879871612085910780760450781543326521113835727958030744724545401705571234030037628206998960772777286850153783129286437777328630781555643118028340613072891371065573428045181271566030632814465631743380310922083184899993463769595239046485080566270563415402478782396255589444429686560636589883645339509684706479293113136692388195736934715770450617696430132498294649551875226106924974132759922059763198378908757428022030262774102540617815538939921910999826825579778828422424193273898341445906589249715430946365509908818153363092697869071390823849734288726015016795561003057152)
              else
                (1595609485154347829285910735080705298716179124114605962068943174688506369877845607786653808919214534947966857005228725417393858152753913916894238409633705819845032987948028396511371253145370121402723220689787749581062144, 17692907457265030679311551710705116937323481852805897879635731150202038238443662943973369640557108988132493699128793433729648079914678886878996474105904962426220094943610218873217129132041275201328923613685306805699020112603420742126188666731534777963862857403848720468469800310321190815217274735546621964884167836304285326329394103227485186211072925049270931991125013604592188483247219173763703263524675289492922727508869583898630625923776138463070417759321438779166591149219169172506311289489032436663695791319738355709691933442108287664274358818469033810581382511779815652504316414299073560776221537864391971160092986733970445142177386422896525900587404301749957527656056202271359700182639641260104624892076996735593606728918463672514861140121716181092370884287816914315008685290348039293991032250629917311778738039280536831575126457604330177274293979053969114423593720446820681742212235088193257128041445126380065975364155496464670867056844357237143947377974729999110825172988204691404891830533432560353281291823355256451193158539285303269396399404342597792823001053166800706979790765180587751699120647809831964706801155226886739456304026049812370741581742033772252861798399565117641448407228427285825708980922952804604837344962117102352855494196596669483911577061972343215410054188542217361613718138404568936601062102054690624846367846463262098409246527722495865135462047799048344179026575894954147819684492352066516671455006679167698881465576329955469571671909498166804224740611762161046038440544030419352054583324957114469847556110394262385997328311865920997415097859851776826945045779925093849346794240482018450399840286031254163418644300085817501108240821274910002421768666757159476580638020083037787275809872713025426963015235467140466988588744774272841062635675599759205673275243149358324223049422094064095327553176451059394254070930008600062221664082010400551796497775343311122560415224311691892973196667382702808088952238512600125930949439949151569748818465298172625017129498451835433755126602043658228920437212705795191287546845398717289684923411030947668103992448439258980590068896487726567512897974596003132781038440621966640077280172485592721433623447964146167047457949954120097004605535207760820147508837106027567434557368407044742441892813628205458657345135027166952846824112646658041581408991647745190245553912670931580561250338249062810316405560833922361375710472332555166948435012616425184647300340038999395109750488619469773851710866089787059407129050789745072634293987541232017051333477813362906242356548033055803709282040174425443376201929758957103641743468176137176842860935174511926746351753746259068183037494578765831380261945006516365385568667924816440278278400672486137579630952657179812906452940255977972001893710892667157194610302895201698678726663877002344643886785654318996457803871120208000457562213029860996163409962149278245803966111316910667803821516802053020258261407040989429184310316990943192802138045465904617247761277430429901495851719992235473660768301150608155386368095443519122542548100595967232149666658010931117136121676141603003593179073246375551677167628781153583337404371670252491017782972848504560327976329384039337284802510222921968105597420079158746887825518597886688480799987031742885241962430557017340487102394171232026045937288845405670664764571887638421568101957425372103639783956481147249285279272394610304509673689420750700675856402282332717867518512467774470655680392886069435481283271924434247098132087343106643965328263218113798410073391573970263896077316702213273549373392075663028076472256785397022742244419414437348600839836609749873512259613356412512053844311497931693293431401977680107281327653963077763909463288624280190545607681418693856650734814214221111875870606303425389133572771462372151834470028510329293103426414019085057383160739304217380889087937578716250135536880190585443841474247263414209911694399614017496136006589740457452004549487848540043671632875534327808519058213862097865591233244826134074081367657187759787615351181249972951260592365269247667638433636432067731619890119862971355077681075100397168617723704294761129489908750899863678786838678285315643590366926545665982481401224381610380126534483113467687024059892844066418547728198209978358221835352242450385218034745957136172570434287541754498122425376058658744404626259240967924514742430349041412062539666587927124025906418922964659168830060603620691949258242438727233707846893836671707393942938382407122170926826052867088911969987829453381558143181113830734512070130192404157124542690970980099153532873521680243169325119657661356211205068298312154353219520998277609901557765298336805691373456953863311141053231052161270771856094523628312585792926271890088937409496577009666741405550866537397234673008150868673106534963931916570394765688042995098625139733122519071816089195763165791896835262326835085736999716424683122996714708761949219688005200304036352424211576596665357486988544254044300249142938852676088726451364560239297239353120242720949695810322945786693141190696269365808096802083227662058095046416403989484073353970409726712407002661646683863733112955600536687081605033261213469384905414653942263495703541996841178831964846801919718082719292933684227423382190198993692360925222245380233264859523650855480496272006379092312118581498031163958846496593573042399417453320457630564757042480261606048099672745785388413475386769780330221931434128422392089297502668132178091570777145164753416441578470204838437985723203326436832176969254257941527060967423198392157313786070951378716713945174766479941489689960428510477992668381887715338443210248194042410558588057449636516131879190292715980128197755826219892793098985915637935443733139470131565233848695547624140754221168673283344635355973062858285233597184450645801261649484716277666041397933873589829008411242470092925399806857508947063694260339151393416855832828104982102900062145698427073328246838010801411990671738772696933930880443189321817627871400477898471418174199746421354517326068376574616127547255044594980028305465950129233986842845328743796729170087066543024893255050145827807843189311246186386075763735228928104573510729882200277899441877197845367119590951095652805867817664829002549492991742346667413129046937181121459911315142081204545931037773746548981593617341693242024730252865195077948232042589313212760905454589197730059232098762742310227572686776051341128598547804347029995309567962702630481552387386704664460574181662865703156127053095996531680690221857331190288500179362830237115869732060391108385096869387828928387132654162031541150292557431117963707081456167215168949892893801503957140869215848842610214382538943524414262535549994679855156760072570790304560155827118002589543747929897616630299272450450312956784092646343426522381891736084923201364201833839115644227738317190496995452963295286422833125514708223529172515383045474267113329304499437824487397200331554865825115825437200368996990311630588335599015106405865430636852021440158890509270347898185501823684433123415814794137780683945565111494158281997991342044900944337593116607085273725976476498196772901423060408869558545156552270970881917544445675218353828949025312976654033402416273462058012695855104)
    else
      if y<25 then
        if y<21 then
          if y<19 then
            if y<18 then
              (14034369918201717751796197083202268846931699987007001609541269544596799872391840471689283795498231616397533365658215641819417914460599964563801689567057080028707493806369893035623018159916152255776178421993607729119408944824178311168, 317362933546029401422906228966094383983192951528224373806394144029100732502578821272048626753035429417983597133437738654444891613127345534323042881031333452464009086005943026357295758680770883214886581490080037286433379162407943663970828445178773516337623941448041392438630582264990064812531847122745574932913237557821982573063418701228976619960133032250799753216465199197118836482796589685662823700993911737622146134826295717158833687606705763786537682307143008170022493379761302586662098785846563343235091230165687607722270168167666846172299475374058602562999737499307562003188837685323543668616038389036437960807963506636981280898943515878709225383869666465050638808911336244041752397710156488575203344113931704305669609485746929517618165461907156863503376783243562618876302210018733023535029573173296587346760523151488175245640715297306012919920577244891255421661499590219303835282118145525674722605392444983262410254413700206781262468367434186690771800711711299008957818070352754600775873147757109369160954626330140150436509366280561901457142277868116062043745205721178806894587852046813661133823642925095517444662298490616733549940248072374906720166569496998640926664727899209903483578103365385604768331175640713547733702253440964976471303801362134808784541522506472524323277573837021223946130690532422775990224861778402900994672854865797915704790895067090584620559048956233788260588414729725698919463640099022214405304016895943420983321752812362557131111994257593358748111970216802015545680632015867627605425098884730983991591285946336436299178221553144778776061866586085604946246394151562909998504050438324691102766460212537128020716725564426442891980936629217622296412975719949781260366620700807051006706861032019174632775731984708919093411860453274902690290529728855776067217590619288663377708466801492610681708699419164010340131703333150096868637531402452459035896607517963345976905780765689995472463613413456373516901866654489301106911142958146849662701568536161072747639346413880311059661790702690184951685548673971175814081403055159816713038918984440564625812381040341640195213883414548334105850638699874388031170249869869278029820501336457615123123275617225198785052527355018819141510334768978705863488316146104344931581498612071467652741650931604765087032139959048345882675829557522089292938086329190129854289744768028906806565810179447690891783116628445941556854965630166410798070032079385827306450070121410345775332114662269007927855928408443757411091135735730305620559442830229799042041198643430828461215865866797462827891469528685957465527261936082805289498451119578741503027219815884591159221021712305190054908317973128738006869443495509390551900623295940037813358803503507695313115034949313145484408181746853054154579748256449948347831687035715528413992767864094525544324596188504492720076915686952227356072105425980898037145286771828614417414132601744769076671497519669466936596854801794830809541833118513563232340817130000718832514584701108240080471864840557313515117154487238197172598520432324051774812114420872817349761113859900137070555920026001733861434227801243849883367187799735826917411235314109365598332295768441730605663359698565718697592115175214911201298416941132722870329816229464254099934702885313858784093544634620017300944385380718773864550170831074512848719112285854451832956643306646718677202456997593515050215405019167665168286099545027347612918220403066706117938546087109914794216488775623769173949124729372898183314457331009221459651134347495833166055375248190460923733044966455749131980868889628920422596179842276031400983475846854988229330139529641371699498645773729013169016208790054185125207339599778569088201276490090624543875312777229383549122463906026713906358482654467867170394537368905713108550973964744458297650635481023350224633188607149137453782107096363402109203390181277276979834614099948516831468783170835608619390814473484791658916467684002719623323891521371696849059915402410778235107220671178027067048141666182170178674778041490372633447294492410356149607915325778539912601369510604257471911936911328213174553954233570755370872539757765024879198078547955053826224114865499593482409502113256921815146016646890406120569518611157890978242681211022338213081226722609313006096007836643188967299901027284936752183869559668343568003201715117906591729678053666282792205200405331801558285531085376662081129469821257178183623007663357772422633760269315637544070887397334514610338438739784481913917071030855888756574201294661392248965906546939483568730619539405094491983708807572870952164739741760502509376210035927433312933619128316340737063167670179006148400881358173696999479405807424429752409750894818224398475565666441524683908440744898521047343550562362684266911144082456035313757180584890414950342273931026969841013358130601114218035972860852183769884148952030386126644930824868477752195678135769658357139861203498273804193693777989532607080113808609139088729732841870143292675410240157736143002127630860797865284322213221948811882607429920792474433557901018823340464141534335843603755911190710125603536402626073865707590595561260359185948886411583307518651360709276319348327794248988058519489681763626617322577925550281443838403757317365556166622863654368587409239077150109089388595897468321476728453238189505118284948861469048800578468453446885686622334387313998473528741347824809138772964801773244275876309527169932360427451575312224594408136985874228987840587203482784879211086758727172878880674421915358621551590845126682069657235447795667673807788995216867633358435040642239644939544211988421606947797965813913051318289138169913818818260604316170254346096937313851239909611654437218523398582921287560513414166116602301257853578708822027860107970308571721310379430494351248639245146711536092678828979819402371151107691331762176763498393572248128182838607929566857263752010744768450143867503254149879089288616284276799495048470298250238640773240583331157295809317871291269806367826220654169648002374113244519873584768192330518939694280636526423314188860569513817818853653075826330196924483656209561902488700924580943309093100266586853747175408202450179177597434390661643020351434231598152525096360225548152028329827982182265046178030391491247470560848537767191242207151139854447929602172354329515856877573429066485755657630089640530111934207580960833597588412299561003319832607778959022431070190842880569649840750239414983906686962961740490652652926136845012504574266021772363914265487494922332364219238955410951661900504076008169961073693848508487973523281384158080147615788013037291046976882266843781461858280946702568442158362759392824944216571552271504311516028674472323651827848398476356146547586782558769484119567231398028823826942795614224650477556910646874416659231291599036117257910627618081152219326380151459080583492767566407895744736942586114578174756120507800664779292590000001247053631505506994409776620789455419741543399099695858704324855067195825144079468930411278525759923756564170015030699536092700052678176828558669049524700078324157807033232786567225024885361270835153517952883284470488381959021095457023861829096489340393635050694208626035916086292524314553149275559498025539233312944866478813278483177103970024288282459049228991304585165018133467050728989062738757539740090953080501868426690404609670065921808159037976477696)
            else
              (123454252317303021035765123192880369798358203187149591571945528628253009426375921922898180047972561100142926484281418009603317619914419980875620076908993065704279192957242413677212064581855015065491641047640411444187488589102019814411396892459008, 1261990855963930510073986317284463934064901353323624705251668913140404594140578637778963248125426222250706689080099709780027552436527136194569938905711557549032523183917783696521500823132293897710400107020098489523317208820788028705647889474330291411425191307939184337014966803719898704621932376816805425644186683597453043526692013442905031765236597236819624863296594490703744280520130488836993680597919996995512623857061058361697106594577052790025206444870745261294270150436385876783615430547152363134139994668988898758698021521447980757929668811090166450007637152231663951973079062383184968699663701173095982890210252575622989913718968175541284210889504238392942414405209916219056351471311251680880553223145022133446886020104893942285166881373640298339649784983571061152892567915470054280681663438538454669602471483311424657361365836225881177866952973459940575238822909768441385666726245422659285150031833307218834771660142828652141078245889977892841324721100825573468810772128746214408105534019715667558335798488401071887622430841702096807680377132977052513076110567225589124028717924973178805091074103572906397084388605026373371854687677752478355964625652450848600083966941867517003086863424299203389310051298130336704534429756808869967495418050435632532427570904993682977123211821499627343318882216022078982916190019872214734623462423593291197456042918638089384854259631531839259510091804671719657382457413392622832706744293386773371128598018282603799331452365973190187117028198315500455807231837191874606683438490788752968727727950007084130165918447261082317270944800798109102033489465336583063027116655872756227120301485994063914454532437772036001808267245984392332086149927203669989089434202227642371731541320783845020693731770608971348105384519259689836100570738429751632728224247437418191849997758461622133566445688016515338552930119030667471799383313416075515345253832007976625871356081067049036201481687907968349912120782030558503620258599449114929600280767582144783190817575946076059305306375068763829556570747661201496946157367418527484455612528690550131241713717623029374900281812717730919006809920978480954035781253478010605261124596948109208501157909055869615016845604401419355695403453274468459326893066625714339584828463221686953273960466916634492883139362228540860360890927937388012993647549552871945865316811616231577130122672218285363105956691209230812294720374349594312787715550674402123315827306673747654448856858597549705861158813873511911173260798138391050449533854775891761321028334289627701699774058325355293015890278318746506008463453696365332495085325731318155708654924181887601515286720441819595984218033708802663127668223379323965185256262053365016366571540924629010624343151384418533858552055049745056683734324898700051819361259333615608051912822111542118367361461521566863901477086760743009212893584431166389763306322195847462563234127042570061418277246623155536427045028064191814130941189123862388893657064044828793711545370316483188907614782943837403789873809204180376953508137300951007861031409409783227201155833605467045227140669276341281754013647697278696543316029554307184684376798012715335934749842539807860632467350196468029783905851205921969831456880433578073240493955626743182647089045203820559153243427602317029215997313241113371041230424798425239894087047457923454400154736876582389847926146422222833484499030294564571701177759238521832390619375124058829126855370816649352866155452716702785500229088273420414770709197444163839556301562362177323456336871951997647802973667615992115455880088129605087006602384893431404034329299581124480984980732421013613097338172729399112881134227180399514407879088135823590591159274543820489633034173304277478503701877909845371346198509616285309848627359592037687283186732307081995121024320433635618547306725034884270592812094601790837368769536369995017460585520660894033579205015043749719911493372045482924752204743646436067239331696662548707583183731877747766504905824219227683593052830047168924806003054373028716694293553606709412345837993119322205552450620926405757624219615818149634259780683480145702946216589773886616154255207658567110442230712268555437932316365839876572994283665503206625058534523783861920545376752503159973995783297852707623699290279083409549995356962852853746901218086689359664714287525441961331919985874534154502762787870578860782095643754065785596457477851200777331834064552331229679930907458458117039743017282642491997856433119472564754850223071808222238355241508606586535784666353167238605294741972244703432531439318457321026689299838111850297208983832913067924385041030973327868067035166105090991312505301021972381984605045015322958540860405625273311895941425863365180293046030211908545494710437860737900882292091180888126694159937861595352176570152801530083238648207012477537795637381966151315725149078480477453368359370625012217211404826548568846735722380290518592758076015802992404185726185748287973307709554250218438357333336599778341248015319318187802065765074209826887795681056694553877599567974626005706047139188299398182146738192232778426426487310821808154920688464652308582525104812595955874058736438776103943349792197643292999379697326707627988960502293128595064876633779602407531601425221571952473765578554787208338299172485930141468136908790880477762032348340558476179105597313709380338875566741457712996095261858585183168380733666292890774901638672924846782163310228859611781763574035105159781686522330205903910979537238298508909532674661474740941263546120901154163798155419537134437507393820414453495763605550669894477395474015096422738488329559253048555845440399866523455540758772092285048988914731087487453314081294555081854216172335156381705000509736851318004625611999711178465119197382637478199402390585192119100918926560040700120518879545315339633992346908080162771828103839614208041534910995116681896807555231488089421215438926729833916945088615505151838007746004276668204265568114114226087140248919663194245166047250610916559574888607044873030064731577958906208542053710578807504137603888233695191232117084523240170013347427649418798492869610021153644779397454811608946767415941836138590221496073160158747512996608957243655715300477084337955123677716530106186129826190862723966448861917332416845311169296898994084471448297266991551894080968842663290942117581039012704430502634735441436999386008325487701578734120624041457857871796205317740392763657961600828785738636228250086537203449333820493041458282537363723078890537772408477323139350354455402099524475038765962868957972934703474103532437513563717078263068328520980184712884568589355512520267613759947001111551784109288598254942363572888633167557474388096027666415767533753732846348305847341129846890488562864614063961207040037085915488001723735240045827061127383354275751067444869930660650881135772234466111007378873048462339154339883550256508690580949777412003890799442232011720670601025353009994695036926263065319412809624283236058523144648211301097116212661946780203485514898029032831301524941758101666738218435414397643331015867940032115074504271465273261951662048191763469418907715926220205081709842852686013009799742187535571432984890990161651429232841858080515970733294228371029432007505799308496517320427738410198637416802757613925162785421322045956246065450974922286778657164980567140445395563003162848802502988531043773455152849588215810393811115733205529705691065631970290636099261873185008561624875791281587413174403222318017503334653777108477868608322402635295675834206898446426150524671622840844288)
          else
            if y<20 then
              (1085856205860562333168453462793718061337370618071111633491762601024505697559636138917338293163376915545487927621297372818199745279406253658425097087241823187715366834798471643416913048272586110945095640642078624627179526981588835456095212212331521836429213696, 596962456111914829214473911603529000188603053344955962470924029186186973168131717021260646102529564733723495514394227498199037127992374912064688105545477991170637207181824726076002594825127219438254882077436021955111595777943875638599375461586224087791463192951408106405659766705838461823568429488063749020526938209204785841832902662957645300927878192225820407434627815408025405650135400198357451793676438224804917564126299468303390834174950198217113092306085732644315474331449829005848296578275398346991427493936586166379277392206633341286153189344788800874206117307538042554824116279724497625926021591195815608650706016045567214239940077142689598962498796138724317407222081503271674798778111847264975893878068621795477655224985701958067823187707236517178304458871166624510216657966981629329659236446726525337672511100632527619879573729498596981824019438593955515292023918041471132814914305961684768522169304110205380996738327578065673832375873469278613688545637294677628936679553029375445472694987314763084805637963334627507158170274107579187406104389294063784860906114008509458290888791200190044582433766142391673155933456923673578375236483818156563542779051215828742409539618913498954844219080756568382296515014394737593700612187056051707699139753523029336461672650859480894243775606011761552595053794181379454913801605302137713725502600862410758098456008575581759539422463101231599906087278890503579699357744646341063480347718404075154007406785342266470473545654860430172256647234734144695451792041752703390238725826157401256546936657854992083285971136507651568304867017687661605754471751936215234138608956008537507016384704461445139206624447014135183195775824967283986528744387452625781662124904687628747117986869594453828507410861731137803566013711848768228002794349342471496989478887080016511516464755340520232278033349039889145237842642183689010565476362256016052643248287530745614804666132859813562049964901503738664799354438407867631590591955673314669652585232237037830352475054573015363801516353893771216776820344486875797179446307224667957987771784420956301145545341267685765698631970009656917412769220784012774597642726351424714171758175504214414149572435009648922760936997076447423843790339565314338929609406149350513172804627592994039907669185194647269554164230244327915122411240748567824615109569551637642097733613491141169927290428432516441359986564610180923370055482798899604005300767955643164064136698482179504032704130809186051293660412654335913105053185645109734953269875378175586705578038326130563017514803494279407618303643825005210024707162772754640593984091497264431214799720652966404988816303347296378670363583763857889914164815010371441938404302749994058640424199476761580820779843144861646559300631055591696083547575204382540058976806643883442071616950987434303795168778860732804295630765792233705530870276401148388283450574239968823143938896367671549387142932833547635098076521795703462381271550528765130799746374173210604925607160998108210157251173979876212534826578014550097248274834221375017116640939747891038931190754846342141527812667112009001499427460172468581807240554225629254515046919785930243552238191904205479897454176436110801019319815617165970823635523309472053347541980763593542989342289323776074793546069673703214943282718372903051969605342689126003503745866551490126252300802315363682866727218003788898385950357937676296735083131025354192043790347479241620819959077000374462420489361412976458154036214108216019989423595594053972161214416677708868225600966770879841285862306298138298333227231808177821294224942196470280646480428696924488499254206903928236555019022013575506711250313046306762399959153256375862393034113547998267394360717809239156299059035125995709635486155854740177497360259650070291827466078147729326837223595214488128534091137423184668265081998165413382753581940732460545964951786531616284370451345162802721869876287943542697341445873329670390461163331996853347515890619752738493288270595783968171031434904158367477571460934416792904136929297456519000880514235573965687775598388321194884730803406758798647928823501270262130168500766973961391000148387557794329756811756169129167607776753560897853381600473182828614416265335508665057370610171442552543091444005028816185791838440638258183372922810832300112075955046573848682362702121644471519538694831503902205514428225377880040077780366453352842276020761580798175989056004339384161029330458670018991661038163361947603942651932198909135875339751030625103146011456575216986350801404475630891470825165612365033753158193397700872301479783359245761738090513722722204745463659663796808940959673604887636639518698789540490838396874023164695775283853124786308072283005414568346950310701871181481745994336689255340019337521436807060739222833875792267050230667415273609475845445016133735824219420394978926029964592093784944620614807964676370397577108084475391481930040954279744042568146775256208096679581755082384431116927595235392613218461789555462839482727342692497464151884726115270714691885684778851963312252721258692477187367973537361348932265135322980905106214908279000468207549584731025776260454963705861030907723317689887411814829154694318636615346645682387515743455579499936326055425250330082038090160418545542766548490751788348364800470057279326173941143548111190199643227966267178930554758207322356135721966813893609733511898867526952977475177402952961390510589087449349014437422967032446159726795151094500678807936440392626375365648261708839438384337336243522046108691852290428753896486266733679479993029152633674152624661006822713901981160188350444483067874903121707744100479218038919517524638406194594872047636542476363617428895404234631685018598019840458915125869062509986148870695754448035020193074601606725069203890788996726501398773988719520102775699695708679545544569008844540689296911048757680055448601385645100227412722349036437361189995972781383465371727573012823534106794290820704344260742727918262365356307896370499043882557384531981040241628375446214283824558301011853819764162558820384731718126924632586367185702533180763918991367921238056063736898728113550532519349731315676261290051524381098165377761940394806871683959020690873369091855280131940947340981704256449180364443280695380586710310139582454304732245587176689174499960574623989805437065725012402746661072945881598716866458989984215789041927662689683709358623375646613749090185194585499611883991661528254264579498851440875699823621659514052216929007121994576063730589734000322195459851727228482091905244116612429383787946478768493075723465742829725381893134634205154606855012284800339773781138443128664479249748569133636412725722433026305436288138806437394765707640015978835101890198437535099380419316219510716496893417861947126755288611391589858360563499213721608296418649741154434846572288586102068049303534456741152201277202921319289012625606141732113002842375592737932493609560568050830621753675340751812274830856123867367359707775705281822646899948759629890576918980632431393397092119086924581061119876285858119387503203794847359297196951897297268770189252006357585867807544285613974655720433071202249393480061049812877058898025261761971450237349662225034268510739817074993268380105078482089634139007224257414930577536616532771672974927118096413165909091514592413807734727942228453816692698049685545192336661327560189188122414817466459358047203005645043211971083013887554322113241574594231917935550315627580292537318369301980077848390101517203465040613278904420132699596454666093014507476213745126024937472)
            else
              (11680978518266483316739628669267459432094429588946325063029134534452494077088116727155931444269760721931953245929539905226230960566533452688961965527275292351056008957044051555009860811835281053477684415510659050891662646857859280311066225572151464610539776497998227570688, 6788452534034539217549960463731229046329460095732835665991341279891008333623946094427546832038342852536854541792602217652520329553604562938457967831769537736929866535810087500645210342778516263259320881464037953887063635315200889279222119609258387955930954830017541557066163172436189562244935596374244065038998222626474235242000950546148637931550219099857642079983318572429433340635202984497760673482702852890254882796527300869897068448109503259467456406502671003477521067233638610333559960067594333878381924695649958329600134867418948928297021491766500914369581043658979935969135538016113561824407256308859560089016053803867657912656246929703693161284469147763198060801980620926371630534412270960148490514326396294545799624880584955201378581435774374236091291990388885113596582111071794585896326898863830132699666502657422343170206060083181496554309699190885612316001341066599899392863970357464620393197667536810370120239972891148558632827628904813974999198824669622604516246313730013008915919434510945836796550833604844389419560862261375913515648105740905271359877030070201650637815974880533334389706960700611480746893189410029031435994963814820510792393677548877252571848653363905344100330042485617452289811150428841811270251663074563737022189788512609834465195002634902503317281616337157761316162907607265773630886241395555199572429113899327300528250059827403194931180729606779417007730402907365400178588015689451763804249614346204568588315722692806278313743834534587778017113476759886213562698264272566775254169319137525931140713943111488827973827316761408842625978114495101216845462098596440846702504313524436767351361469881470983653980885244987297203634608034952464584762935763460493887783274442246301636828445042237963663611106639544365442916976530694889526796631493132234421729595438246672883692163086612328324758722359996435121716980414939463726734463700319386713579997994998059520312474050198323577514409498704333654557538276059678240984153403538825949132751532205935898752440409196902067657270578907358281789806266888101213882332775747735494589730952937492490070816971478268718250645695041791535782699740549346076099623388025091719407308574623865342438660732094155358523721336115074876563788656360248120296852249857777557231254561457706633282178514534861834789861547281692982032228002935642141654168439212640576394768622858593298959667626818435705390464395938394535949129423859386421977236112285408577678108955484059950514206659874042258959851557600525862134211792147009517229698990532224923745690408082987449145693939598547361351996226570119845838333125160415920701435510157567852464168974193356318398875306870393369550457232713067558195001181932425229893754242103764484652258701391361035132181180200693371275739994312363879867610717421113650368216113957525074225691333151695978519064736896653967931545120968986105724082540361573120059364324547308570645154085202532726029778591512036874219681326539180716719082477761542940336574861960692395199265935088735415465659867698638500930625945122206904246731755696111313015871943682616039284783916314514302357475582042733648709681726104085559752805538136020208566590485273388806676807940820144304601125850660510971712467000805960750448387330242828186979878999785483348518905813885999679285046312863431722837293409763056475001048669800464455794732612044940847999543667362680535016772170221986486891405289094745604665405946744802163203136017689301527267456062082421188440142493318319158238515080763948975020342016177552970432435760987907165719270511888740469849975323646596721030862835461212608861620266251739729773117296301610658926318537835685752894974569520434379441688084036593764188666661015734623572364458169216247802188219492766967298160507608293950811803708760482887672503813822942861874293070926466478532285712670261950020824518450811543159967566628296817855871821395924074674246151455829965943927178350991360660546682357525500229456311374670769769505857038775320468792994620907637959592789485421597022944710319155944348199645507573156332901679032550284271077387647193738132029947311635054440007599402692098759218732307403187891504179576393636610449473939434949396693862487422380415619849893743901001814160554674244712881522476945135919610047784894069088717118205915003416794828290706110272232297707591606997397279150285315573635156754449107338652414970179464301735014252689839945827593770212036703219897660984062561283779235785665935819200316751033306778126084293972457305501554058602184356902192801271655857947666870622572094716518283973611400863202750111955485554210419415419814897931781400575753267213906393186360989362728557475707465960356177855976660922856872526410207312623004688943628847643090857536889495630304144507890072869584387085405281482135034007742611582414369813946106345487927805248256932258971206132750308286359233108394409070682435640353999694169476070795612834412508048436781752995436932981152897724947265511036002255892623141021212427590236734606434539785993206191293585161359305034807873381762894762699642716645433686175930388809520537959153856261737297064283344719799652798107066946849978898144644994128123883091839414555529375370217357520252904148417516352581223322016409062808190027674601994447720903754679882184479680640385345993723185858996119951289136164197514879535743557498194381496627275307620699409181723497339492152308771765401703799652571942331838834409957313491426253903245583486492680373085221737692640409427422794021406187023687224066517809358113760098947108984180230595035165766298785714943503778915215762489597663543505186728286689311033182817118165082632810813201753362630464397019564685330689031543038859637504259165440273748758686004683453334347937729689430226927319433150043649661014289351855924872040786090836038029504524982041357545236540676350263224458208065179728400815271268650582257060763977312021490632345344068242729443641345702562372136336749829652771569520064068931219119885900343621864314872096037188402437795966222334034482754294490225240009456425232552313541015680785601814642718536375254244017389533738776024954691082977225482655896647679123274931892051855803052908639098219050877249500764231950015423902126488450326286055477805837521593531173998314594518256913547112280607583001570482945891797068366380456657534524041827547092116633257188380044000874550886039792269554213157467489618582095815491605662033866118052379353627409251568872061456726815042491660763141173546121835966079575590234425554713365614005644153659895114872266991736605624675810648156787344825341432911050863603138384660053496181812131213915777388180855477046910483812544880419486968425239479443699941493563808159468632796549087472206041556894614103656259469612808677614277194773148620148026082664261114660186135524352139035897595615249411822307192170889056132068405704918975120237630209375213486517981061501403039733326704896111848029605770694687125704464903447942737575422854861875907785927188910289499204024149761592696137589480427873702659500421442666756159467389946046041792658387263108788556464953296776481762129254041860518305486475200661639890112455583896457699802318079441453993771692268174758866756794404979834327355229998914939135184578584895231919512365914880427602920406619614924808009520682321750748565971110820227941384802767517593375218623876012511942518101975993518222076357781620506105312155332780732643684476011687376542960184602852236553831798767967542079708638399945762283871848068221729880178056363312508313306668593785756355777693016405064685404427708134609054459579289480806697177078101585176808544592702433985707517698844557806429521575936)
        else
          if y<23 then
            if y<22 then
              (112040811607447124586477724046428285815262027263056708714040005965778358448753637954204794233660576497008476696892581173470775737732436115096921332370603201801491642327336543815818667696600116199093710143221827572113668078826883919054754901433844239493586059913703003274589396028751872, 889190198140367193636108793946796620226711849971498296501680614673131952452568570106862542918195515358317852232335267099585997795911158751258586010263786205944971858929177775578582753785427984435961293288806978308436478073480334278406360094008152141840924052797716143571090113327925189959614298830450379538629381143373499456409000352971234429174230057753956444231828714353774698896213577631067885855195171023748324494030148831445102739731299831220300008037309646877940411167639087428069619036438737369475292092398507870312778625993745080209925801252548125683047007503816188871535291407390643793929672627173317368682995965582257561839975769882651815879932912493880358678053048538634823603321595154658721894554099333887638436992979242047986516043542792697223837086969674195104319727660132368415080136654647230527183250755577737926437952726537320341460241216781072515773513216432584896025523284601721604657137038883647622036775467104130341370461763239180770296750950072663608018059176155590927168349180230209446069893416264036889736279165153953264390821120847763343354367657854094999098246553427576406419049185931378744106207374174540463094630024027731275256588570241978191234582719405857602296229685886874266802032631414730811701558175688244385867005084937986841537578044236313918893615536864185825735094927020169521817649072447287644920047638508236928772941979825838765753061897945227980656791021212704863470732669926513751952717699734683678116622564969692133008973722336587643495667471742996317888054763450210812417552887579857312238412192883512504097026553605613845826265599234522098670043099071208271172607016877273064642151445731465346112123354875646861690140695742663305824781111126667096573957610452430528212671480616635347904969205091957086549912270995394376133517358725870032321986508100194243722770903342319936333117730797626586821739391196246128218990405479078500374747307872604942700120080962719726495864183448789579853918199824758938432518258649484413859247331845789558388773376187630580283156365035641947110497926574172968876341507980684854215229975549646467833154447659889962443535524948126259450114772677734575083649129944539189477037177260507241146872483290095917824034300941251154874272629567168525755166507330861719070942833951717561361106093231179179672242346356587649599516414201334620619898169164435242488195030934989677486366345697891980717652458736537857720857180539966589461411979383728346170858947041183922777319858302089868577476605511126186531519275340486599118419914066848094331095223817107534804763987092035939770523260191930086933954630908563520001012469045735468477636587872852848294242202453708828375346205111565364484205628051679803909984549234724706685220318401381917496847029273907928321043747610888135122520924138738867716396893492020698789715517852526801629789880444670744382182826241805646071990635014944473239428499364246590817245797163725240634465792185480444980826979964935555338364489757798844741844143947397596063811823088267654830085066070307626555766319504559147038787247152963204100001293967261554570860877290733213594280096316884822638674018813750876601225877969565031088399631188404435141918872879431268708502887813391956183488286684711397509124150752880485991139688953551872670654479825720988748696174164364922475123152948817376174821106025853338070435675204470692529523217326187551361126429409753874910838146712074467164431768613245768424558198675164737901981989530612236090848017979160852707577655930594109935706016247564869837190312756184912978460806507788551395883613895782301206011236892933184057177553331279932696107005937586760558970925614875297774962596653808741630204770304965657231533019388802105649871619370064511748118310808356830883073609747982285404541631111530113431427535836910910869771689509983069160662228612108028688314443311714865479749746745105685671791000366713178221962780965427205888876506809592804050281507807106826639391828254018187858968782527054233062877383506006811024306945028496869318974719132343670034824397077335551154343196618266779487028104290800077982746865441004641123840918284496465088230048147278533696079475175366336388331707856952142428955818267797095709927171611619475303779089961514882378501442390703929721123461006634863407289523915034751603408776265631606266165221424500633716084389706427332819100121416581097498819723878773723654681096063982745620980784585012159712194274289802057488195280828445224585035206781714210880549686808477387365558742453586158155350836813206687254113691299921095379312781419932104615174410213642287965420452101129567864856863263348925790294060576340720673262597164195262443645117242708070062173672386139719175769393853776019222600588960311202104472036209540240866269374447673427671693115854363276364209897692360348492937714743784214542488763898851668240773249472976876278363813294910194572656760479527650303472534254563153635310403278256275309069664912659901138382518177288998167640558971604892239082642063522192312530487351681028555583524647472898414756664355757202364490405611274301581015298657117203400818763509629449533513149082099120716276404146305049480549851283342446000522628668980209491083483263049347520048303501155019423872492504263618170984296969612831896717444070288292358018993167305139741751751357678355089331793710855213968251332304695677552073495536054069846972750978627929822500253144915584866832420269426713297756028351020417698591986016514846301437567406725446271628500374500853474849584324837046430872712904461959286662933249455396201534795845845500990692198747556475216004859262397728860180039375866827959254169996587022525170077885815345391697970126920302579558751432104163828943592984282936669833182150415502271754302431466141277464854451456847525416712281086114041853022264470656373931599961274916323591941648070720595740086926953675081044371181494072380124649287784243252793378813895058302892085784968771175194912456765025051784763175359121037336126020486329083070992910249955079270520235148055525398155131890782032187425582537210032931361624009606276157197558359172429098798955005020367211633832947568180438817456681295065400994049826321422383678067347650299889162379820009796956999058413969706155205670307555544412778685302433703015994659521136451765920224330529516925100858918744504686290459628230220288007581092946949901140676314316817472830395168080320765892001734076524340582370365842364162372171830902895227281487542852012747217570508659653851079348405542324445996733705991590628024329640868469375029055171493722655042927658602400795187558397701650281108286275227907779164467032307111993911987621261571726763919651183206738237896431453995143589356450689877898721574543037852360893269519703283614627265201347145881231992187812475235469715555261821790854178218270595040926694333286012291818430722591131028533348093109271411094756220397285513218199329605081534721545143620320081980129336570226335602038164593560376064971795457543524451243291355356741397338319762357131798403984961291527463821771243036569953479517600562869775736386702220697735462646951085029714628458755894860127538852102609782383862362674298117865260151561293367606379468180900931351578909951923333308990311192499755543172174216258531997588619841037543682402086222352355351442851128645661665332048672991663776236373643509170074185035683228483671936000002629390887788197374825860771839898126788116095060169424808173839528572933713903200347606301158088609573603394178009700881141648531258755209434690617141280937185057447163482263184240313471324061225189527009609108481132736988148336632062002950070665095640745904447541169189692785492280681248531777032663047276675272664869106590102267683648075053662208)
            else
              (985481328260090559284781433201247290263223753430821083742926398641074335333541666926044735041408593854415157304938007303280966624878829652226194850090709654360223436065980151130571150142584365245232764853638035331152156973943877828712098074927296371007844116813328814846378064781766527645354295296, 1124830421927723573976866168913035133322843961029439873830316424171285052267968025964040726430883478001054647473801347781996409959218480747911655926511863753274999580288055640088772795465244271413238014101632390804007256203663178359324610703650629808720113522429228444813313998146541149502732255191486202907431621135653990673417029844274117171311056566194283488585619154026380907821158218469476958387921850799359437848461726806782020786550438936115521351469779782311707462347016149043100223351445098423343546744697199897660045213781620274937743296067001256428913016748993085045771311285956110256112173568139898769920433821073640328083577404484689058296220445183027563659327125354797528721039204186401323504461943536779096447498547451293235561114456927860835889205646127442000836295882894330382926963071066188321639616995000488586174672355743432813513851649149094453334350210278390811885932199166124153735598743377652232550492558748937735638283402682867659208282831448739398578562607551038756915841600415342922138875105454625681610495647718746609867421374211763216108515981323852066024045058325762218131058809096037215099300502432092498491331159420396663980798185795098596355892030651747998172747151350434716983008160056388295144036538171257315813091408515091157253826886249387883846388921507570374821421665619115278143048589308147260650134368808772672157080915232961461889609233624415630457183158053923237055035098182708036397199765376926097537559562748542425780225078585795760093603689660273631473596799517602297985468057122025521109948757835335262226797322927465005264557461550334568918994455638839650990405872252582742820656231560048317326305185846263374583990435696931215454713723265210298644381605151081273199116788988558275326730426547751305064609020109725997295581116412620193059299870992715472298967080115322254522875908499474782943917814520498434080341958267223101221855756411535235290981559122502773844884217935007007725393860608914947964783572448051774120297856648819237515072017044457807402182166804629488979941468658946874956254881396147995239464188311753338102039867360441661901470344271035662916939478863286672425367802220891745612743177324893130417603480572303469507504664228146166950678822735091572511884375097614594635726723350820090694969699418266245182892771988024521233483245910449373315366350628617480865913975396487867905260913183411790888924418632187826395911129329363005604565684228816183238807844011177601296445844123698226377220407360889555018185844529937713823421788918440839006373196706832956240185734593180064893496805108973563065416413954189201758788647039714246356199268047199855099827538492212652200286760375512979634613693225270034371020669157961377290576125416484232035483392212120365742716230248548945280304634777938311603946784642386711215040799062233511890286581736422443166138312038184682722594507502196178909737266695314670766817800654654353640300496323389173476006454666157086451580645421891286108705210401242778363244445755628834933981922084276540792339251676840570620230581466419076363246130878241120134650336156424613802986889328454800556125199229224901319009246782798923538597700991294391677276968343529632291810930603979989667382332215484585734821632329653856153724715952385307901705375250077275559388205552098598691969962597360019597783711723478720807425902581956131173365957220077159331419113548963335016283495810717572660380643224446126271829197259879053266449640124511062699653622688466646364429346260709702516303963462503152983297757991601043723482094613077968716010610759602106395294369848316548930836277263668652878431066899383436351024837275446404686372189639953983387470445536715014388885164254457185854778293499310981728224879915950898960463444872160315230603317563144212270946551755243446875239952101873237763796066984085339532473378815805876291207228360755337490129342056492623080140583964467149195029650205783443609707988864534375090440980599827270658185907064650181761529513361394679597424285706136376680398119591008524818540530079747071664132619015810496142411775821726153688774805159166745150090422827532021150537568957945870057400831825617245280370811258001751306188593788939809217833933233772924156207736014663244981375842798735412808295974668433333007015118330010338074167424107746782652857267208777815600544341916683414220879161939888216612363687600987791076821576937613211839758673633920215185774563144133401808136066375311709993456864577586106041359024031748071461592978007651992722965747478315363231145019320670306385138039510192815125072041985451402967084372421571204376933353769409298508046053581638997445723078493676367594660873536084532486325448872181444593173323775732511003272303493221290163631006330989269760847476675791466665916267799991678679827210461681993692458779862735556628847126286229435669271508663923073665454571988027028131084623330956188389098087312508582813657749424805249946816815705822485090611584916170657658271648013258345297673452720947000885297330889050693327108727454061048513639661911876188257843334569637109780367357674160935177908726453466475261098508859895912882052246741055268738647538308803531508155524689512480191369520095949668176822614397668296962132344361001024059351773436930904440348026386066179628629241521713648911836649068170846185406173303329431152382142925692026830586104094245252098230302674598772105812830401714900826269604109877868529713340445663299516867621977312496935385999409302106120747802375979328450009969491433445735871755437848266563553289665554376479877891331491414021958944893540670660428679965213637091173317385960357969689936361303184544115860788909000067538165928107465380267635648983210596161233183422971750292393020238238866647811834044950132973614085555106989186371172559550605945417533315818777410339829987866753039290546864095338578241305532798705887991365770973174778646406119851375310924955861978379175358150743326167034482276959681243077405007216657292400717130112811491144953751432975543278144034583395361483785728667739118945303421329815954003519810565336942924301619408396729011674033674998084061474750034345263927979797445355307033591337595000921724280103934609690440824676202124103528548959984308708120578151854731850523251311270524547647893763328781569232378146149591432586959059003181187794067507925388166627912440848216478149358475756805560486875469223591266272297287804040103108503176432885330038156498258387041664300284838458186133392720048138191203611678360304370258984023557391869625775150977648944335103777949331162794555320231407034532560777311780445246141582346035074728507446010056823867899333503936128062203519460610414015001043886089586728568519905135913114223175152350008765339409196796609880502550817923470275672759079842212486030014330359679642726982222797450138558436142294310078579248788080369261134523802733052984457788624820540011838669342793708225359161415329266104355974162594696997987276063225757748398419908157287380230411959816032796353930745534725022541060493207628300889705990206850226120279507063791421259018845097488628240906833535570255009049298904722648607405264979593730812374427253744041766285373723633237324882303304622361029648851960411037314077471220381604057170685833439702238245450116018378907362953897061418360252210448157203468348221046429750567238531268224055285644619493384592992377513560308856757625140091684004887616235473098752128098074457938482620858035099002741969268063980097811545325349372368913455705865672070813629256011737413452106923415387600000535456883395996501944976644921922638597000767336060121251840)
          else
            if y<24 then
              (9398697588614315577316756766179447172061815232369188970159813576867563361251944042217923374512021224508076406978369644866676966550148323126800840509999184457747778055461591158305157563218250432660723447315827449607177910238880488042337564549029244995517501822904240440741675491003689857801224890887710628904960, 6873255585845206317483753852348459432679828879315819912087046295286056109263073119832650764347645339815585103261283600199791650238554719512865820972796888882992228422352841119699866073513130478943090297485430485428538529692518197686273543302072569359454460542874839099849061947456859935089844760315187908633498803684475571726725769326349340011241169811415869556192548111453004247455653670808943099592957459993841901569539756637836113052129495149358384707731754012957392046649661352160605221659437819393286720810587820152403564202922503776840696698607456014660625706005914470301456864672820638229374519174127373820112984635995444656646041514265912267036723090691779187436094523171128051059319105314007103124850696385029846715825673142289703947727242671774510828374010348886242275240374523246954471775189444553963246168535097686445510287770189000557932189337642357238835170611414451549856478655457554503310910200046395941609563733429514038812731624555181284624138282409320682928382155810262107711611805358119460453301994222826718467729849109508442993471365287386449776668005223879769146845901048165754583230996929644077933128891767591344086760384180645465834702995043123966565586270014707154790694041745184879848552255689802813520651161953257300388175492431607579773134347484608934292833165883035422848625151319399374950006030567245494101656000906624074285665645384291833277561333925108457568122510257332362884458787919455519324768964301186969087738024570869057576157885138933566710223007569725372469113304347864735847300944735787612313779793690593688694015948707646945657512213158974932511746821817606924144584094430270123072262674199269663086488247951690015288913864828312084075040147907092970142950303730738420772305672149202631901961085510468263710013788699267292406949950477524860238106722389640135781276153526014298512340811321523778799578301530381397065948997325903872251411255684054180649784469162081275832461350990089153469323809198451577749315478953090336007617413141485068266572833855689922840021707817385295538810551831686038421177356228474961237275084644241232243189975611943935720545069278064942433331500950990446913861073797312546600182969610523041771237708452867591356579720695454925073091443170284463661651640404991759438430991721336505698740448281207564030334615553845878959601207987500020353934974561121831957016970073204861288019834407960967272102801679236880615173625667157585444513795481580060971680067342250837085312454195504079259261216178495252464483492618489404787371507698075486774100865002122389064438174030277213187723997067087650547139162876370811572246909441279420934966513783077301047878725200933262185575056658630975415507870640654259519639746028936357825310335549120156883462441716381837786354727944916146194763202607601927453421790751488590947224852353585188894939052161447383091074868382977744248855701265208898263020826272165761199594777337500276645711795993078694524844251266438553433510678128260461897647169138945476003403007516117729771291722170459103694468296463191994690768752583538861422602553367329663249056696894079908535274044302126318246707634650296274901500946698973460556041881589272493553337894399924855779855019834901898996309130972106489825258769842739359469812987579789392167993394809958395591503558988695259512585044354789295124878085816493401489580451177573636747575721292000669703047247811753716949997886943702193540475804716714517718485930116855113820064895367319242947833078723370842459802882623244112546985928412748985923598766900816938744241591578141723741883319064603346966671127429680092911446083204552789118526604777693194341018015957240009706019449897034427359110040342269809294881142683999869264544237139849562170967114251214150289687280433524521769188492593586444839136878584249505839020129177121492238861516420277464671982081732657614565960535826089024639245668800960972804251629110100846954354142821238902559562449598039178800916017158312140020056629088887038522673260935444399742237716689646962074501037004990568240822834489990467973273453786040225912985143661482179775618772792973480310443040783270225324126629768067018211580206062668557381126949091269490625078781888866062936308091310470104163273743450980475613346935596195309397975945771930168657371620931052967202373395769536597042184877114545824831275084055728616022236495348320592076907156972000577583589041870071109377499062496110306509487686424097396780395524599958665858474687176132974756403454139557392931157792424937498480093438455555006212097466884056544523736042065006605497003421916559023449399397071118947868561426408164852480255963746966869145747443295355766444982615869251071231290193261469376322496545748948339983018483348142289792673410766146707488889157783045758498055150268263550478352821848717038971432259727094292984226451215060724099843903923767131185156948153402601774843197356644018088985144386845889872640037998753564694941836364290773293088053805321127592033768185233931194711518169174692052170161847252214641710782759093414620213797298002354338189323425114680804136886958347441556488889834038619546381444002896411925661480234151584869106313387703060239338371574732532242464789221777825024485581469252328447009039570610413304123333133109011336312263471158368147285859396631716476521237295186200808773046341569624171519049655613693210367537563044389139525588295742321832555130495823222024377963333645936356169513618749056779990191591188790215984975417006540527572759035347886644513751887120712866707531479367357366867218928994311444648762889477747251974723559241173734594626146053824962269069008720591142649278314866297253215825953708200263584654193570762942964168044124831303593125780793421713411980164411079216753739744878851687567307695342382851439368055670694273735949396010550405157880521152869367944329862495489023584124069034277514380495151176330236098751602473112961739757008592371746509481400519986517350689360884036778083908406012561050501921192516255534570964816150614463677041610462336643097352169950621834868710832288697398405624604791474556774998707848926965497825395056557027951360515311643991634508073870357046532138037477626383085302517525043459685019087533978673640235394275829139054916460322015571513987607003397033304006085169942782150111584822431669938033399638829287106953311832388995338530412992086113700932844463296744898024174083211875747916495681301712155973761712001022989366174102637868730831358535718539512964396444596515561022399318973880139046006430535210204650790258454424397161516732169274094721595962014899581384678586761701787241675918096732847053041052197938725265260735438539567387367402907006330246649118214233023087989240051259607005745669013557764295061569449017816793384511647217005244677636730463564353754453624099165988707251921598113774047328331608928956498238396040236895636365689238153351367979603764232032654874363205010491550097000097027368446361082503187478241907743318442206772447104314074477652690633624836873893289546681123471176851900448312132925406300948872691301985850748715497506219583488764417635170635584213162457672130955541783708640679892622961609852729757353752970356993170379272036806097927217204639809186241384028494028019762040250807663204811103020759786058589186472513551081421026646387130957365070513034110487481874963290806679251317369387093141561269209944311676568430209774404365261538923213536617271790681222709749936266994201254006324049572240416468965741219551998677724199408424985858919831170796890772591486505381586029649232843021333770881976324157110101907858672525649455273948518704136196977847643459247424380800843567374285858511387979053162352311658413550149318626788649540467020665481756503189171755448158313065630941642016218216956569523720341373845504)
            else
              (88996882634477642059395012216856433879829328826590578815468864041738618760330459586267828822515629406412528027132571536594390694377848257151253542195864488135388341714303065814909909730273633074968475156157241437894715070492278143467816367805068640576513255646379667314467430788768922858758124219555330923755839723244617728, 2015036136019150489251860707122121021307136717295099989339265857150059183173865363495872573932228831547058592981238161381408120859844848487247957286412926786863264768476258874255484789756466943490078363308038953398707466252820111468455886766569020954007920526797531372007601962565657032201665502442946033282334985398472977467757622989663544351129240523993501657879502117620908277134220060843989298964753363515210789148518005245902407876368523357186474227749925652420326529974544157032003828949759339952490382352026802306796800968807359261228159932209501990659043633433226399537624201749683360528655253391767232946928906048021143684339751579951765116446974712852347839493334761955629044668633878217340871556100129101028602679730889899610376495393037702954494957043424226988914532016488642289677925282305474479794680331207466290568759339097136076199968842171447242488907772466663560615500291606513396604053436853880315002715024945331433558161495397412197606727355417642877432561800805188110260022128488365401431024095373003543604729638182016633179735346393515347461900286211997728657119237834446090136571105517985787980734616417503708876945550269625848268849090061609749728886451084371416605577655238720097954996233385479786769777726873006276016056338989139472724176234403958662477056514423354131092042878060268520234138397647668308460289976147523425626048485730476757435870092775306128563770603852159174182819198172616281162136935310206697945260947413371277390631879932963754803900022151404781747399025937266373933868643900057797542351552650687904614160674003070546662305789671986862404137504212545614636912169442947662875771018062944925889073438878900444903364014719310571109891461250631404156210876914152623408683866778525876213256914664113604239401947290710352337365738141474111085134697404472154604831716187714729979343243038039413221857543125629839664893678982507153294142924628829473781212099831398869063038028745735742528949722870024839256750998886104819483455064783748772041204147988636466831960656252025356602280866656346504483537742061320118938329315495124891368897583946605929594689348167490676855779001543551373062127362211103362678758851880781525918318678246293173266513268494952270854842124622000438948830488494356052790644540139397353044362085276732775005378030817148375064081489394507532980427678779434092137543300168440424239985656652890687967420296741459140179351068144710388614338447741999217058357191535970704404179955980818943118869569761654485244220324059448405125926176551743384952829448752187998476825118452538390873003302900046247776274517649406761666125836988122257074221994527691579757975185971245658525487615408802001257941856431522370541942654860243500285631820110804052915529194121700840735732677153820564473939224724769996131926946748740039212086794696364191676295989663780489275667384674544273581244359388516180645573839408576761651898455264656002583144973780238878229239731387449840805890019805205452462089770848431508323544410928501850093368017594404947697839246931548188181279328874572421706421899978562884684391078891387481489835473063929835233147701173260014226402981192911465297042904616539883198425787551850714754344033052558268262256943059499158731494382890776515849569059568844647970896965503437661713455236583062628433200803718021028772474365173035950044632382441653860180319559421348626086965544060247468137470212215259306429675238310896796975432704326360744825070752020921706295571794776617941359328105388089620585580242133273724645165596161907047878208914099384819762604562811633861634024740035171197281424126496066275724373117382409960098378331885522752860461775907791954558098101369759813239231717172159380113138100673309377932337224185189320592343410623910648904538449256959049572444031609487646378394737686203167778913107094258046706078606896389671781995377250900404274202979347510553602099492474778215675635998796252090685412132520926694992592786798001950187910052496589298418370608940174092837920553969139265852935648225619284106148365420829526300778215089192452762990953532942360982450499810230479819889079241764894826680303743725656617165966286967257540487388913651839929131676831236620709017667488103331372473157872829163633761380147091773782173866094116550403692615338030072628995122801494975181240105051991798434162560417814758298580570575863637983565246624730012931142240794618110442724140652375257836783735461747984444631425300642459038769821970832686742932275463392157675009771427900783261230443652489220052910652287018972604330215904058782134280765205210897014492664117839634756757643997988770533660437435118392507040462145894037180505049031000618694500374536391940150015697381705053671723049812687426219948346917320087904758944212931203785938980646643954130728891607532185263150402717251926512515491317500246823094525323858211213253814779230427309996880582437746501933804747332296254951679054525178598047719725035486522173042149964132405571793277935523796328185867175446988877535359526906143841566561683594195227482875223711771537626286940636365086277450170269060184213335180917222753102978527483673654747201719107790806835161961174035202041821955433888077636092047522304067725790878463945962206412732116456427117870370849680108070242369333781673474567878021971600033357136164233789496080564072949577208569306612831845359748760593792295877720270792828632074492846987960906785413321163032738824177213724469785938787281281305527116576086403619996100332246994355539767165376968962003101200554290524083660402152203022102486897522956533317543871409427777498056424296556467127008465726974208220278687130143408026477265054771411299547059577029810523021394255501589668324838141012184719488288172254921159575972106133315817607841142161754494273489642139110218401421579067476363222474933040942826915993083089098115263400062074734520608354597002700104430092188251472766472487275120696354123252109706339882224066005424332014713864374127925705806484484366768361763243651087980658660373182255693904224510324334789220550074299568458478829823967515628404727460005212511601365943050211938880611116492926042222285737828348251219871960484364018542036754939690433406018850447468048027060302539192904339950143325581312618617313831153548071654793684138368241206834640056533471761040423463511176449835595569202494941001643612708159353414259960341223892584912507179167701267310008178875567725087097016010427165469283082860705489815742978643824165453167670063181749169608629721654020299978440904613739228821076842330714495744303378756220695299989503039758578317775375044525496099173444905550021402703408396273152133573183828684641664907638749873671638588410333497443068901121851204076583940009898535514309718682394236005374470447241961049818099728686641654780879056698849575947457717154006118994034600363377792325450408144567740271717092370531240156876144010167146649294915700309890376023789437213629574740230424498683935474519207738538101853680188431096546902576570467675426154932575375554827551964030152152501850989995930328228698652696418799221291100779322346609178461951742753121871700637231432647859086375117914821810045595534336919611616786964683795950862423802482736756773524469645980391131778251079383776863783403889261422292584490717002981016018235567626222578609340855034444591508093535535126015109806997060514002783174942640996092423938159452903213733203908714902073821027521856513495329611629277655247500280917932466311299633847180485542339458361012319504982725517247808691565567409740844667205094693109205587706490359952252584642493196271616)
      else
        if y<29 then
          if y<27 then
            if y<26 then
              (783694063382138564328817488219556958357048704484532237484622002313539200297550708140048606927123354784669560749601626780815419139268762508090149556724788102253817026385994984333229742896284298094671242644857429285900973992386788759146233267017002661814384254119001925641639649523549488170082293669877454169812973874915785610171366375424, 906006337329080581396381172350523769958039658651971195007387222623126742324960330243317007445448619755884605880319277278690124893136267975421545494057279162883055551634571589744640462782222291608533925078006659153219702987297436631885988257522571090211983645492267936111396083148313106118271897158302627990271557118003995249457431076728576118670161769676642355929709459456205376228030191250223796524823839419615971831531392584336770330976478268276558977991447734868890262521793279650227756326700934536957783117291221677859015936401523564822784960463765738917100209549689379624684141848833307085779788082075289493512056891790707902843725031030057110823660944605167679432722109293979815262623061404981636904513575395208687816935914121887960287940221221477179236564433217736007583836524316992319656520182377059178741419266682773379123676726616483726569791823057254131821112732783334527275848896993158238088622927109272590741154341003810046154011323565368058561004480824612928697546492023756463471879113225729492431108827280680834459658830770586809935484725545424267034822899518706325762243766748027220881851165691332891069544677312726820648885566119720183066103176409738352267593899443847621031527775214212469370181048335662432135734320717602467145945327202062468633847524338111387138651156703775316634702650962635524898558673296900328613708589936963925839119437852352594051181612677503270920699334574068347516354087937694590005384309046937029544757361403071039991286208329060489876654928229814947992900090997485578851485223623415733636552183823285253756893540207014906464846300533492653743714126662303730756809310923654186495839886073926456419443687192643724282685324166004256193067619342572659447583020372916558549283696285044764687268966916815246887350491655713534034557037032870025110975564024753448398509223715484460736075378571500975472082943231314362826559565412466766110071026825622695611589624931283897507288786652474779780036517537465938158766202461215565592739412153714778958648494290118321772144644690574604955113649385193871932932717625426726988430279240485937365846548421591066779000594480235242649582415700732177070651598253380730867446108883847421038517428637360930180361331363084871556571789311586676540271375654196862860456897431432911132600975108004686932084396853543223657194646825744763846999222290289795562419705945104505585363090963241557563188909718837103311223390237162206860659886186742113256282244571378459296236787749368458447769266046929166259524276411536214017982983652351501104029838526121773518689366381936120719724865495291828309613669121114358649382463225982428909375841081632729762042796450232290008161422542354374094409716349226259196387218013576860390185033636230028640301864328300783416092363778243227823796070794281762448250773515726068418132644118155361894199830932607206436430118165951265182882702395682155490186439460811805394046943595328518671251824914281927838210984356301147526905409517854142433843034089012274734429440523454066708623184989866885345021006939670823534351055111242739183317720696409405275634728882303101124469311802123157154110639267709507619769137488432622566807365544139771184156444179715137685126946739093540028148579482422137898604204338020468107022141688984698821348442575149419545858786699497210376843419684219339507568328131001733909560293154635863399481038647064502168557722724419555615270575478593281683258755534133397674061707400762992170663590174668299980249086582343538204533443688923351876591516168490274904351191517311854576250594853995834502187594310257205556503198772873909242156516512842467940108724857960756422354031753575011137736001702777909167751015002314893732351975492226810389046428011468984978552012253470906372081339026706058087314938676788646378547997292514231131189771691539933383618201258315253073545044151869214813736036880251324190036947699560064594436580522022964035306513643614689504200878856839577482544200472466901425907432677184419262013152697039132663643730127746065799931102409898377759918403648374450098302273862772733439525188323107428603153345183909140793235195970525281283168157283835686572297714477842562925640736787575658201913666481235130778709532568044317316238631589849407761790705494346372364972767212232184408780954885045002675163862374953692633686256129922765740257717574805766156257128911106856254425271842241361458289377045258059910836237034575427219002742778132511360895500694176845056872407024510121423596650984996639904160801974114125783997974415806861644668637368311972003713271926072324640174581762990998201141183355892594515822120973549080824072916660951699825233349686192382051192287577889757119174495071311767010547447849053463850036831387765131227737201005176599043821276471622626476490474612202878461478309347899313424365485991146149220410263845681432192511542149715328423111720064366871458995472634274765230055571200173546490708533128047108951079392123973793812351196134503125499419153627433341860581827324719486897499261570956430649439860155660970819912417571741721293769115693658839166970800875634203202765877062418688168312290500808603251397118352536691195308221102709917004637926090613084044431432984797790534683615402647999944070793905395851114915747175782451545121107499264972911339517365741826711333710806754831670610686156631207374620770385518778037672261683439454014791953900248264681503473465873712799362547183916063851519312541952686454082816089880454823922820181931855354832777494657209282709061397858661181705859893459032297639926511762607413997615248215733473733752964121244713279971346219245781451579711392861984075639967102382225430274709200887680294371125080419675946582446256660432534988402141525375278250329503882456553145599296314647590095146342283479070217973561582309814337275220238105592885492039050422493307242280165155877223505766824441328951729226389053989337995987449560014927709680518369516151496897459790601780908590133907698246566934548028007938642865352477223980577295756853710552517260971133061976439143699827957999234683018409374475424412876701452323258638822894623986079662242691744019913005686821403556584230394898419421306944130679900827995794538454391112046758364414938142960757012397056771332245020809971397731745833032827935624226130386515841117480648509422052254826924145184152987049311718738783286878761390459888987149043879046131753655147802235828014434528017173195546719788153883305453984602751321724033261450283435651206846640541794872341510619149623771665519664601058364906051041820183819037953369818856375976792725352785016963453607726910348919080559054706455404694556462280614425050132926948076514042917835960335063826152062102984998603860097928947497508021219930616349596586008430291787803855632169859980639439502958874298522796383552264091493369857303065840775206327764759917317752370146818871443284090050254626368172408529976973083280749548014940277112388654750175824442256460169598349675520033287149076591176967957220100151086775079008080509095756936610118057262396613468350870216505603225921121694728176619273992042003659221669763985410500950530406347621039349535879577437438392328283399746818913204287020839457295355479137688297800684135573256717661531748746161922454969247372645498784402180597445587753900074288227847921195060415277778212058665121880894644781236431698298706334139534599589151026629743648772609170106214661937428775695032262594066602864649911896533918495022044162414830415766434501468429957514659460194689811171661982208400963989464179520417004649265421749763113063152490613890600800001261998074002920603912253746334709379349838695258159469789255299812556800)
            else
              (7872201722711370216937261412138556215663831955655001528696236144717303854771109377880455019278461131602714452656224167182046193625040891205422683354807616405216953940854581113285701865051157073164828374163748715400743419719902186930272330678969958344189997081959690134022929680911373342481089178330022174602030057301871872070479736645384194604007424, 69932100525803515371979538425981406361121654864162286519581118021072511712025350731688820375558204001976805118086968818732873628034518525115317157489729544754745438305065382712473720382265809716149438206019677630129040282975543554122333973178413037399439267790235394662511709265471558387770268423668446306529543018992665759906965575714582026066897616859084643711671878692453280475062886174104919873721979104196839676700709873537423064803564626380567133971519626546517171417427132073629455167191920320328673970037064168553567074289875093148806598635516293654074098405520773496408702065242134688768171611203826146656805004022002076402950444945561420036892657170227573737085996522303828400945755589759980053946753976568434792372959697887827931704708222781836402716750887302148840208401589987867973896742519826617552337029752653728352181121140631964479677336951745639089546513722668891926418062941736919117182280006249801276090049203207671441927039688795255085530843973750386148576346282425267413701961599947122433945949709486702776988348986683472080111285989312922492755182464930041645297619997395051030079682553447572634502538473568770381292705883548533502350142416812420062197374800991880327921074053835845664378011445120677318576457055823046015092052187568402276771299354828972189922761823115815345887519716625605567934610731856636362957819595730862249202981068425813631666829448570861736702507563361386819715516783980579540990730493278657471406510681110008145503058337015018672862124380515322105915339342096729815826637217755034057773365562925575673199841146402778059976317960137326830842802691522322262965674964498452530528278350935489582067900539675320836049471528640404407009286958874150930939210873956398250658827619012016723698575052295640476837264896452052884265981661819462538977332894546842889896526961398694283760306323804786137918352418425975286895377039495409757722856060615505121917499717485515256089420923323114345849588352372370442922953688735922339427159361557094684033656830956577960847689149383559777944538233479692666564977411014026474367588862165858281080634659886077979549511600144159746758517174790457251048686856162184333468045738185433888991508352124074125234875465506347725652926678412476552961572133640914190845301068097280780739093831922914242621662744121344850436902042838467300954581381730530093368014496524945256548612505560144247278972888143474037095776777029881080484434877239778868717836547196861014981164087324894188227429740968021635012300113798086112867793576711189226253046148034647293388962015980861052544342129860653680157075027252107078546873303090758115898184044959441757813546626657697941462873126392758562051793064228671660363496703258391156878606854716416497502704037401063615688913042594590084561899027965937865507295407156573458216964783043654795290468649409513071940290832103172423488436109772857290083830521409839680040693132901235576508413362135925841173150395044312906813415828914400188342266523733436169507300091649625054134480741266425178511898725582043728881214231602139755477634425519902607867905592130604804327867730342829640901839227913132540733856223191083721631242238874206329703690631347048371124134500030728345916792956193534451959141968318818739623722172522283096781648502389937508524865203882249986810443377245548361821491597868830233513164479961842914120188082621914610423890434794233472586068740293478435325374942843993290071899731659288887664206232354101318326396722816214907624506989235723504055211857995305536446450919026867349231654909214294909753787517603266465051193087374647920570904969620254800122988817086931548019438807676122678844608524419962796285436615141091378759373063954299851355760435866959349962821165042506239687326370049596212550087684168114388843697095982800498832776688501753962013079612080226758368917461711497688380883236992758888957905386316440547785503725828291726710193325825461034312917254883771367249545610059247193271974070411400352001896162947166868575676307386794327537407850600383547131573149477068150227281181389285120471053254782197809064529498084641336229438569524594865682369130630927684182543861000500333449252429396503569114981416681865006135855650416565124784133561338878221253952627384906996927301650936945027389371304898609401638116180121323566222601825793400384135426775247170052603349798735333784872509839321605689229394136310068381732795178248787959476018848482255420678371701313866574060224389552638207085270583941912355596683265368550450449376704104776662978802653947174715619911726418892461043443275013857070150766796534136131362513070322609555177862407902652837960288218345475591457230450784768657696423578783340899129182593581709273814152454379300934958972669754228932697227603306415729211979606983847330073921735270481545926437639028550699675008802124980775127362682099637846760073481103494144425014215532144121146885679163282812229484776751332939646032149986640855606482248597638810654940329733721230702470581417860274013130882616058358692552151111976804373314940688104950402247287717900828036970794962121324040707255875692300217890420732664510353567411946717351009756474753436322572493889591566245988059400704244450221111900406694652721846825596989502720575323169285985162649798227343635254426446629900363463129418356467788627543235976236517880092874441827519556924819060017335606822296889484672424338107333414842565381419994762034464458733700490995417414405003470976433480577470170391521897215314764303735151796142948851689614878119277887193740654117717297458951066059302433504622118364926700336916958819531248748648640919771564989892764129716839946376356954539832199996405933169438061062341922287034556428894624097477005451247586823472413096793206479249819786673933311814035310252458505799468961239313734307169795561989126345502432815246717299813456798997726103474428785835448143539753955494606047692851955816937425071360991232047959809994180606476976095279467456069464577897074784723455463703670960698421531988564116437567369046059106211404077421903356221517359943952358451972758416943235743318261283428487604745652273867760771509317791990301626698925986486017031790836341956636371600112423401351993387193592194045918932152168872064367123419957727186758502170772378581013207808622965212306434053684282511074089893354533403307655799901469400172180603224175788576834868393469365993650605900281883711830053019555607453693515901894228286418452174800277090757003461298766702033716611418796759474372262258837699628137817672236399216299424773291776514365046555733596458152677615544766524815191624526781565458257174101034629397788769633617221881725329249995296250536258184911095863162437130594160156903272770237110736370431639231777040255597473543646290299042554123258748975394885549005045985871449879498275633472107541143711243276428234158086643372759541339251791271344628697319239210685190097912111403346019936628201151652351375515855393116965180732856468240172124851035813332863697889849660150632667411102217479103194250868922186966770888985782263253379730206572775175117611832366203063655524582225829195393991449708067980774492777653856362471257404382631181629336741666326146736613737736016195854115556232749105553561507652971644063635722395564400053052552970261009354879905782018874648067506752174992990121441357317196138457997266322033118122136104525550061905288342545382821592793886681313301710688118529407910919858905736484537881810047061993969013102014412196323282371712230073813918465721873925796113793918804159523272586594017505549147622101735318725228147299892141689084424224373169523520537866132918797905392478566540549753351858256009998284714147840)
          else
            if y<28 then
              (65009368534152379105895963181252731264306959401338569432113588215603518475368583389619993962959774763823445518247397764725329779992314597463215797343920271552726491627864769501292314271548113087336977487534552242820662017670502009743194938182214477697330589034704045709417276870833955901589334286707475822920435088744997169604374145456263646317017349272564137984, 557184645086562154853668842768839532963441605595888073961433952480897442255072643322492735341620080155520445581644840760170094140182909597070528362455744969407459509143787774105790132509680643526767721463961487537456686147906260031969109895084482193685320921032921343710813953891253980599625431018977322421997298416573436759811215161795187928959899106586494690281609772184421571107151416746909693922428233453751978004814259213420138004846070130194640123114513188331387501243765191121544839318777948590101906698377586797071534803862177429935091471262724907183679685733306402439884261597911615526046585506779278072880867578641194693801189474718664263200998606621610264633015358944955361998859563703025005403997321518090277326928884069827834717861401878507582474930503414887162190184365474227930108168014887502248279495568557511117387665301612037675784491416390508935344189982684973535040734718888158226297260922306475820417143597188304248639487695625854220168118162091023928744923837411406903216124421408851681052881465214224554776678911566353099065656131576435895907093224752275769032894297451398112594856643457576190307344765877828478293920792485632292243948296359348876949275738147827172220329768464209685925655210115476702816563172934153534685182865529840432887520840347078218717339438417465972873585694181669760482767362570392098998856120227439933566254897302740868398156668121374565667221344262441928120198780419570831468931521041347369229907120249514568082944438338656315281958029824024043194594094408807777115845481762068008877292282386407534658059894056501318419394230219188915316634292413164957581822830116577133092660361261675902632041393053623401435646644748601879290244507481066453429529278099811319414821231694047226293950301403980353767259106202822327448081102084734687635285722966591674920570129934155082367901571265051219756578426701467787644220795408799998979080362657746188065000324024633911998355590225138423332848945828878556328505168237863462805908858663756988498292919180350001699954284752418080064546370309465351740017285883174410349136522176673214840398413696768792823440137418092429624453722637887344802348556317680121882149280287518760762210274778305602577216681397490123628891511421136193891595425077758405738906016996838609479751729194615890021505476094981256478215942330443658969386580289753465829777731287954073509844589023967929416395939280404544806820065213214430240149689257671192207506962350453864270058331668339526955892955448458427726500232196160154837221618407934031251575446580488490893006740121905215462364150499911690541009047971116427672966400049006859316713462083071600725366610865721451309430115541793803643169679810635307848914952972483504293937848019523619137407556479854383223501567601526675852723388568357061875297877381950239752465918904682838412756655336808034134946285666535643285178776669757137904632869193747445824461599551911160407534331124905591999920274340920577302472248130927697975256495843262841027372402450972450110645135250927926941813063565151054192945478224152237295969929598621412469540859160437929324352151107707610351335294662916664057734737547561178257888928323672196992680871858131478336358780202514721883866067840577794070021985626568411735799525908667736446629934939123343134853532136758408965382239496434225316437890559241518207944544054577904323992004601667178850043413418632604481484322535704147539141879037711764706194846896681194081873217210327139201444288031928127336605134077571970900706540823004487247025575920532242824890882918643689443538376450826187493240740198356404061826079772886835407277885617091533737087074524193678228483658986489564808036167444543461840850326154358532163282609777139288366530634432929753489722274780781221314943798511915692003765962792265717608659434036131337510775054867488799287727091434880081100133864106499874886182372859540540859116596220187076528750902644950620515070554858792817253049471883601609328048875059489226678578094405689895718111081279304896241059548025883902278403154408322486078285072207443169099183180006904128455985211255203790494108392795248106406398047662125742234836837821436583029903601314757879904079253567446381224978206707925439512629407183669045696606090866790566509918229614214455339967954492549279848829636783292328750311470019392381283142860480817333329715796996942446273399417135903416934219184422557742708801255584961271862660303086836014508414980515423838971951771604053262575425670172761553290366431718539161673835865072886340540175844570714821733715132965876092000676792350155428929942876163521534980234095619770592737958250923363936367724492949647455981359784003694570521955969951803639498940565980535714638415804489959763396878120065695487628899340566297372121283877315293394483780971605456217008862347141023752481611890207224490652679637877667199431153847522920728900995835409764807411804114226112692525181231852696471569169657281751920486234551668713334816958303274213080532954826541497903367395267710353756287950516244581690516817913547003522743199413501891972327328165940262907188608909830263245153078041614233329202908036809092623728649572206288800583710628454551374958556101452501973532620111830912081372343255341748942114587029298399229233620397984453573671600706241804488318704107804704358500702766113970197548527123849844225196405480195292219144981458403762953303816333243737448628564819897773436689000276509632727648589059495594746646960960394775265904928262804909511010297413223278758100605770511829640088733922505411046258342930421576810925767400397262870343541821266708376453557043774660265204200190559538000355167702848990584538890168315784053208451055154774313932392398327143618826576980887792293131381361059355026981210965127465785434966899747399764457031098633343470411367618443863400346003962934247510276308243795913052241064720293437287089061938301342242592044212579633118907410595004706586421971603336676025074811328094520673221929857518171517923297615912117251533773131952487296570295513715965771851202392398311745981741152397794229012570159484654457462384560024171187629613544166658756081519460826810135836443758054414610644677457760905554184414412107299202292261126520611111378524009368975358031156366595585496018602017932519130335288748355750644092713356270422437645465110457920825857580224155266922604999095751922695071760469979506868396227462856746118822217721245432993631990439578400524328675327385422589070405233601988577761581677647753442948656934578810683020938640045507775839618364859324723432922397075043351671289755043234691793822365391487004927336205210368931315545157605257426459542048170561296194104341851094008694121913397542796624331763181286818293195540415627418456409831399035520268078509136148059601803485518993525183239173391183088916283796672463961941498336453035033106110980406927123248119751339310106780597769491903841339512779581778454544440489939992459320900791348741767590199306481724668786318713352481153618162786865180046055833076647935269760358790671467598158973600988318390886190540413861167217244331139271383490308041460781144730680519556142044399451951231838495821842915870255846765320604637784764997075208992690984490086909465744972157025223326954148184977674421375277849429326706126522063603230773215002314709294792149103323135771489042225813044834369356978365491183939311955344376217082224286208705268937018750902847619090213053968935108530198887663104539644773633968744692718268013092522581469314630578214820701259415826966733224669470751642590865945880684843316946131645464711987656749256466126188896435168083968)
            else
              (798974533037759622521459978885403470111953672139488729615332609693846531444436201351057917343402606443290546753653720720943816511672707256964860366912274222391489701291287882652036815220974060359628115743609368234888738374031179461377922688733520964487748076771339005464228541697753868689772071163647435606127747517361105404533908710422338330604097385747890395288610663301120, 26011613466977613086049010855706302354276970151354840755037138888197352154395692816693779971602599305649444591862585853378881992732895639166305951014396896421757747310428182944858666277958082890723517760635486142026349175556679856192123345752069923464939273837023765144776426400400821015125837720146167727900031109988771843892908240528717949581292604343793085514831378704721841930600708474985469224017262938572485210152061369563182517934506159976569884976497250125949593690075814140158110559135373792236626972339291317870367653965885466474218685792827848405548533163933224740756372829435194648195574719725110471628331638257063480687818994590905468496626233615959724364356873691778850685905684297948351626725756647316222200783690213150983590880555458769632224386138016306181961569395174655890800546308482361624044189295776678375671696725959581605085566317391182172578176888543462073954550898831319546432672200186157706206401134790851172669069096835861187565526132251703445499352144301813213497788378900815420213494465495674456618760317555118633666169833902761857098805862128301766586007530559706770516042624747261701011145718721879902016925336772765087172973533774832881872839092495336704993007866167914352174735093838556422341523508697470041977944514856498690626388751959096065214980470390457689619904957920061789630003175142884198223340463605179627880729754473826432480819173918547921584113498901284604988980448035179281208462228593078116652912782050012201264281136336406570266370150249698032452640700811817749797470457246719812849145892230111848852421827291039205547749335193053132022270671818085300088133483617541012892025682103332302325781760030516400701873142120911148752980141411538956895861662563063903612842199249502435234446348846195284905494040358027503721175291817681011052572402864790824457837443364069460696507706292074949021530359002259166942636803341480649280802372753090633339282839401599835367328139551398682676611271435833316369619137754594219444364343111736019933662118589250761857047181811118200861075515709793197223882022226350852856660888929595567347376743521396402850703243060222467235975529219298618167471133321567588044260595031120546675041961568516802227109734640884138516000996946746427938704959689663579023768832501942357299766203766736716581292140890008615714153919852571864659200331884960022543301966425167532007866447915092235187248397757281885903926873074275521377655366710707663784293543716271488910975479301287626861855868307937113073090785589881644358075723618180148553059165843287202738680738526271166371198355715952800363274082159361778214488816061522363587038642726554184916239371292055212945344884081369238858831163827852630865727599621972134654632488566391910067483378768164102682485296531339564082503722935416006286514464860453343285818394364410350706451528179517807060841597366582528657246724882107166394051134428359771117078962779709750599112768166152012625397313027158956002225641735476126958013100709354459061662652767840768864246780162640711837895414783908081652794316035957744419502621675132345000048981647154038320100947009117794749488723249243186938839436512505443985679895493515089930988985958060403761057803907683303693972507126805867872542949453486335779778113288956205554226367246361506909873729152411695560166016571698874170913363945022762061351496768384179240370812572617240115439791762164042252577326318619323114160456826080591216485347998920482368214676785792279319767548149777788045173364299776362522680294289202982870440221766543912425028780261513627370642859478350996605085169187952939118212280916782194713204792115108178660738671800224261590953059282878165288111327497498172761482487655849127198958584770906528823836001305905941459345413807011208315154478109630611834655155739585621782041102418662803718368833823856596728024600379501444362804580861366656741370870246502221571280578686739956376236329644946372018851296150077384608352206377354459263694360712446311287018620166955498438806230882451225764370213823132134560195762435155284295159211790518155139875606681499148897377257299005667072514423634226228239862654274071598352207724899720306145350371067191032645088251694909275020419937879389624627702882143930032061858943466963245708794008669120357789840552789515943441747506300833210991237905181966557161805510250007476877709011915502177116986798858424362627743474042496816498810801420424198005951128166950870961388538307213162336132110436942821892534876884599577599425452258272677223059841089117689100170565783624271080716137064728470097779721113754429439282968771779771211698972168694813459223743109482298355767480795679499746629696513422621164173980226491299418192553088494209826008249908086767480939797379242567086593711780628541163307223580656108918979314693718684322248451025076166954637362209449379566780070990869049741356374093005961023312838841550015275447658614989396328796044083878722932511563189343202471665913218489721361711578971161062390381102403809961030645191705452516469310159316253528007787705320059597969847017976908346177764345835439566688097438316032358490091086150689685883181210391139721400877145010060083770697310036959958745465110280266080807520865191309747435563250833383382476844168846851242266940864422311628468088270158254603562932526465842450384280252743239371726449977605631690048885208320254806869425257967872549545897724659701412087584458469001760563166111863358550812125487139554748251221647241570727105533642255222385434271285315142153935588945802586691647861620902907168059003354187563816158154048281049857392394926482409894618597517615149762923748419821712292519523155885567326510537702518653920016988602615795191004570882942932808243521553830579971423385484925586802612142992055364587765686139954139430827845271356591118386445829889621357599817349284086344793511476456860474343071347229210460124060090841010447857406389162373230641331387067505839683428665519232185311028056261536844652519005206197417707714307202557001951746857905219093795440117391356621499334857320494291810188305099733691336067753633376130897294632747253561093903517018320605905951078184606260381436717872580919676355603814444961291543550757937872551562616425207429629306789765482638920215105691076568656373508139969289514990016748329383858257917794475957380733841799355381843428160193349392625085826849217996079073318171165814421855493594047465558547922879423671809551840345975313234794739926956931801125896757611314680122373458471744393142307577216343195458214230631964713576835267176252692705022644272263138874358070342016798874164418092061169055555742644189700525572238970623574649563306775465945146375595318064804456544382749482965760199115531213727947940224580968930086189718036509907878034441806409625133860139169217969959424564330875033656295104245637515969903085193911405647299695671669452639745512455493417015495054663346753116943685548406213785964566545613125597722214458493710868376605497553434178092053718233970882583494316549283573972091390552300437552700921956637668721597738280775740730431286863110831788180447325976736746256304788422705506620753817708145194531471682711165076201724911226635558744728980774695995551671593623593130876657729209753729794056560412341905261661091302438236672163594093507210891012841005720885143810802363471902827281435292875515269428368487306837203025147427858247931517141470532424025009277511650012306718939564501657753319733373599780603646721131922063360)
        else
          if y<31 then
            if y<30 then
              (7033220269378174723768656301891831386117143930247004473163361385542479418874946462607760698965196515216702828289050082890981670283316686926812045795384734663173706398604012343859652512045175263140884330511386400461588524117921305921169609431182075835454646522372350191886017633032878862691362772463679145948892496057660353969748683376607888294440182754161951989142661024610151469644906496, 7235216314532080757514255696807522582106607059083785849074885634005618906714574275522597237355607664206753156379788545224859491804438819728829882074920203122319506648875387666243773516934258557546956401682736317672519033526820125379700087988199270756653598195375304300200584870248361739787304530268729452905746265832059660206564280481409705772579190391530780551027226632361594114186265676806542981469533563973982832379590614646120484691178888623764648352941284899531604577928685963781229564510427294683537083831538337787074992495854488009379225860575800639540417572965238918358817091562266420488287197807320497912149038641894934414419456972856752524327631822163723032906434267305815214372977433711881954457474853532598664462675715113744764273060040729451035394297868230877300274622416698533839034440472666601812043531970913312412814207969803791377948790047389687784364862642997413691099242193798366652890569824257298054182622712070401907402158163604915254791684588518771503132866861545421466543690622333948665620521771642429647463107678583948079278121078941118957272885799377269921735814510169543167132147242171771902878811956469342352094247995983805932286999157939168000001839931566675854065953210613558533566124590316350238746127776802107429337602808316347786511277729235466348575084869234994023584695677931302936939394279200071972683334018211728552537272332011594235604977664819281697365623604021771554695976210103222208237649556393810164153808219796378113390957681542985490347577090218845528622808829140768646000182179356738231769803915255588420795986455816179304824951406709131983024357672331205776579793257075464036066427771512819891548152685269874286558074649027023114603175841427475746526592037746465426250998945753702236620402484847407219851351497735776273898835698883477096735756486611974409020853542999046023526954451071457163985103916157402362809576376639260280571958289492181247667428049932388652054919689831812105528565795791100477189524442371455993511365349681818805121580641715276019342476025262848369320943078138228064853666075321603728186827471357530107531183689139171947286790548499652756444793137132107128270988442224565177782748425129474569819552549574353236596096754206029578390858208074206017091366942489932752357182278745707624462232647252663984860190013660816604104361635638355554505366824445890478197164242562689332359084983588398517580228024465611370536469524789988490022813813354469527149361123370386192972810241830844678823728433765941066966196636252873614159422867088973754167599403540968411513389148481586816557805927533650009374812904089680696689913913934331003505721585888974693579687690563478504075814644859772613231121273002629315488615377626732272728547877237176407866951378605360385883976446080331059175954037531048808820305878858990680337398762544798173285448399504365066169972069480272235981294935204845449110812530921378251935966817610324634696650487381313795301347532200800772590018351766674066780533421677856566718908871693244673958056109951047903619994071982170431624732365780165722318694994466475163719580914947662160682528915490583414158307752049013435566583067030651156309071778908360908019544921112117836868385030033908355901526619516766342288800833379527347413145069730420915653030171411671631454186512111239363375241536187335973567810693037108391506260220796709502102241015397345175450671836986731433933287136962519198840668943966498897395984716115197474391913729277043211714984565314906161948315866818016627520752903611993832933832887414378339267834550115893324001288677573788560851991929508553661768468223843783826647867561460540973869783715101810628573966962962380082815549752851106077956565018714032098072257924324175347272729466109013962818620917520376241050647885843173172124165945609054355031793614253077957175054901573300050328932964751454711353288312506409332896665715254477400018344168065960677864687981795282290222655315356222035543848502899855368821100652071586683663703997773283888699178744196166990469262298453239630895311786055400462957421525003586506358918436147642460927352788137508552247246303612860318522554972200061755346687106935808089569498877840761040666528820284127802921708600778358479582793905598794493994210523264234311880837439354378665405947617154905335261905652045000438359075153100044445554446630616172333330442010741657248222636976822384142217281142568370559548650178623513097678241445422721316431239618583658687899146698559197510503180871186347823719557357446296790820419177107961493304884575996048989788044181744381804782274455822767108046053151964459853304448031517943400630042614273502509975365422190827701738731724374443960807537657126779850713673575791102983002792923395039043848519953711519563606908200314910604646355216219425343684332164199265551221981736577204562064902947524788849143783050577481506597855035626077749172031684501127052075107150250819814411635648932774766404049024404911762913891011736469184310980632811040592334248260390369946028543565394156144601232340580523125495835923482865494385096553064405829087650731438282809090781614061030606411006365592404594009954849943478319639446360374590938575329244931738399225744954124304148484113033522211105520165622355127920376168914782282535170598413140110697020463887191319731370631825848356724851706989345575392240803821530507931237563893101016584366841959758373006005200852803279411162600817528423515709274670295455088275237999400586504927853795960850090879351421020465852794871374393988305789395220806244981749058919231681589405465090799843848762451369263597871104625836383008565408311388373513085399641376868369589100187857761976976735195468356371136947956853262729162654670778286478259622096439020123232265659372156193669626292975787145436129018723059634718440429428079274766360303031848620779268282009624588671515157748842367893281508314665803694270442219976745464316248006927104023534708772785348277468897826855822085829268998309993133828158065287966045286993765409544282658934406173518602653209524347273602449412906483980577084793733732646143543861437935291823896178630587562221401531554882399715559632930904948402201462066158064672644174474272784125325217525941592740808528746257838125863585848771123324650766934438973064923803374083643787097044529006068784651028483668699209614784640975277091486846276727862014382887082777059555697341747416707512594417302664412732706475004527236967607279220448255411754606706587178202171942738328131494018305187888062958246149092311095142175529548060496413564546758159090665892033208032744045640292690113426903603296000061102016981370771220423678524119047196756210551008396527404497533612310323719659729585816448420119207753731195845262568765235953170066811747292229846643205803496005107606098869037068965845974027094269852013656518506105743634100955447116843467754245127223394102190774634895174009776489022039277008301749329464874336159942011601049702451169632341959741834633631770561039174476826208518520722537417528160680136367847548684870102305772912473913049735667816233028230067249941926157167469766386182634327536754444985782622353242939096026636527548775417452871836872487871952878001400240295135293197501983355330091631873799766307912732585070235451743655629942491305694155645543580175539005783157285803765776008852710823492722829968955466324410110573512148482342087513068481187963824141363327726064044872331952128)
            else
              (70697935236564941426884210762702166888641194868877621210199571391413746984166645976031413423307417200163584983798367519468970750211808343860353980756115142812753539522746305041669973362543428115660311789036231632522555150409036894169241359153232453365887777885156978958655687740862822614075409004364580093318140302061417567613264518238015574361213618438889780670681756834477644300018231320735712935936, 7565000774756474624240776447976500186305195564916750736331062998905153301103415705870736633179804438161518902322552403561273895768083661925137134302722573764608306441702672029490974456289780882445267659357696109259140552656432611858705647396018086150602656774836728815113651935320321712839135124744952754866354970653977456646394535666185117227156605465349448398594333748558824674985228037926139760979713763326899822682915593608675514564820608212222130235465920623606480438658161071915011244831371666330107145557534337783794355459287245040624672129006626515230986141340682565413250534968846512890916746672242275662093511937932451667256043789936578173508929590231649214089875132396752921844135794415834723330675847900086279746942640587871225243537344972468835497846835207894776065570532875895330314907598038124894968319940746825253163034948443462057662108752101495818436066008574769828013531697636645913713812061100667378953716762286894021965488231591545099171338430162626470628786757132489842092159399059599273319305031504526902034070227886904110170451538307029500514989011949575450068465655750087088649469963571007319428795997838006297797984189808233359712348495516143977179639575675756433642563783154460997083144570866648437634455738013953768309491546788798693330501227665560901302927395964171572888827752404901390241581452014173252577840725105655426412576565803015327758880406959063483749124337212837869867983349459322679662921724369336838473829134977627333479425788356219563281051325638056192777883268546820859567715638832460077017638452144236076763924134365614948923070843162276924248394721881611215532632598677222666149357551332899662342953173198646956054481071674773187084826974794503896834729628707988259047967511237513302368423982153581807761826424286115757242022623549783444594245333702716128373669917991877532323341555886234040560370068510346832584044479226603702555336037543251213532347665519813390776171181750352704368805498729022936736186314167131375022825403592166086135223020223246962354842762096416951308059336739737328379544125905853772608615934162390393072134500866430254883216703769735096358204807515127316314508527951496072197773742773765524249576830433961628361797115641136663836692170294448416885623748775814762868782881053980831730227196528870466952362408591079339051931525723442837144166307425830422488049570297317781651126269486239770573183384342444476915277839277102119840312359663074193402530968498740578396348883368232344673470405459704530012310582628885088738217813190654276341935181268446122066228390651642759589483931340379595665876537050027404664621996857404161639223676815530069833936714546023585513634498176411828297533845715720914242875028171477917000857165301170833526874624992026450384712926545328254090929832667138585153607457554888398735330664092749138544820258551555451890510241116423200123228430450912216776484881888934390526172893137575325516950958798454512222094412155860335090089326253675159514722313193582249539624544035625710011350005797534061824599912910101318410488698020155240051420789213061177017134865925858361808971396472283489420295917078431678899250536448918665453219312733687748575108829576545855697392265273848569886828701940259290917239113025803554777980761285464373030432058710649610568583940868947865494836572861224446638852103943682215794355331018336658421112062946367105677777442801773063798475376395885357984903813805736234210129698332496613953720958322620643116526158107230244516519310321445808286519276564909155805689157559861987113556491149649025517976487395026244086167845441454263542607603895515257878197573705276939104993787457191870952735462464766424578108428047040049332422511200484806862013065057736797965435026284895345648338180650082521521956680005847811886570057527129324939863191772561028656024186609194386086222514412839368978449071163685386436458826671540737533107589539145697340076426592421731845275994983038150089574766214500781759299474647577317504139481535961823553150041008237749444179202002135450472085266115037934101489816800489536546032168392567921160254031209339875517456176441027476265671882870894567309760858933920659262684504431162828143107299569546985348432389638427444541700508184060077892425136277458453999279034751350189660554218966891516766671479015481352023618476825584495728255075625439692006959785249515974563911847652234004431003701164631981731477623484404536933642237375517878450802303219168607582443207354365347310206371455128268244547795965201182905497632870171203143875075346940002555243168834175695446117985673902176755725206994015586692967066086685138225813087021538421754928718660007426929286654266013075912064251108931272277941064845713236394110513628014248683205770931185021716903944717409842195688528888046544527721678685041353904266609215731622659416244119794131367455436013289909378303230209618768426604524979432335074064019220554095881270540451196237705308645098550918346965413250026172307174128457725885221476887612450779297651311488272709641411992671574701743164125897476342600140197754896362735475309122138346823057857828480634157771819625896768834800704527962636139373135420004881005346046651038497065881547258784038951262767864809659492219909655214372892987956767088476335322561442060629508827540606195206129167381038757286266163333366675510518701395517183189329085444139506552070102281000213551078409496107433175458962878200939507601697371232637405668908598630426409245673826790874628937049576597492672620333491005570771205895637309880186747707046695652775184400757682815522576948764171768303084845534059832198113287745530454686984878721937773821075380743980781255395335356835727945147084069034242978170982547232818584407509084102301876234914020951709692185656197279177542842288062931165101954374552576863015809740951870581501721880175221700179756753760603274488517787239529125711700175509754844932837988350993127126120934706694970700837285833747257405037985465081549694738688150658120425479963708695152647924180578788763847374497241848759705170731323353514219703327835414706437715761277396962533767410539610550206585455220242375426631273734554640130281417725409520374183634304410166674026731058976533397893649366069111393317893053546538921361477685621432985521068772049366372333709795887678725720117622407538647408355813173219314204507681942871723449152127197168698682876774836125820965550270365525885147303703600560903150121836848713929338560515820668157988246828755229405626586829485449637659047367176545268245760852698410145062892713128065218564742018151503515152540302225086304772086989942176084358482350702172792127740275269720693760654231379470137985024726119696776954872220869135420447903928490930499435907072250781285802764751708279367811700201445845763958084382302966982102479657416394342924490339492985801314000518816116757365114855868686942537440092658129758645235553347467651859334144190907865338955960100316650504467994014940907061485552597821565510734486789497968612280574780912708025786359292974704018357969698634610615031447744589687986674419892047824445405700089748811329696333347746885803729156343828103365105227064402356925123222087324146861881643011211248260499896088090852297908514750732308367652839836669209468866420370222593623349323735068397216223993901177804785361519915075529767307171795294551585059710082522503307355012355321310808635615987769074740013629573111505485824)
          else
            if y<32 then
              (648049626471404987999921582780510418945125332482351380257424427561462372751378165489188474901843582092265568980402247154179435091615583909855902946401352904500347146024821233326049614527217021953162327131660321884515457592343760121524963500064895024100494217652317803902394627475556557280336963102433385053506851578756612214282893842518572424165803941438222502991298168804463590737330717951488765263335772021981184, 705685767891104105644324943302819970640317112824362386951910711348274633983028678619923004912587985227323697301248442403760491583230468173563738491716622557795887495511307163807141311912790858479819115194938299300067727459052048759566218535044430545619236052872538300663142086588840719864252519867494816601627648822418849023526688582740069173576403774346519565423643251174187155714111672829831012458897822927836312054065833230170184754187854603650621504567809585211407611821439011755320693224512033587622345550633741750642211229257053256304495575215690120378664003823113614943753255169610552768800548132577138372093834621968997014737611074883552201357151505062186983825416205036308428580374781452835235063938993317700046924237474609182955977259805124340222522845278710152284224025764547991574987457182236690754983985815818511147461725065332683946744076829015981838832147995557304278163799866350288105781469895804103017320720246315358985039885322907703124674664252475100357949755098733271268608457945757525525216830538080111841813763413864998560281431979296326781485246250754233085928759141812444910253081104220079783018068935118753973718256519143152843886143330109332998797575458816040394993271320816040691447290158679321527791737883340009518448231160052853577080031724634460419863912141617772589580089682202416131145667350525334596201910121112417339498955439957336630751123371670134565582161239621569786358757773477393111109050935469856427437199137710525972212765002136302125007058498560597108795679917613909790438901627828801781355968424500855714086089448667259645958258755650361981416387125446409073358733991781932441826112202073570028182619557950405705904543853172158195444458272729006778580773502364117977612125631127829447401617419456871198870280103939938187400512800453636312549250109417836209599520470479069243588859195000050961039644504271401552089846930679127089032831341729308713337461444447800475037623769478603140652305843225149738249060276722876748589207267315960160795853839818403136933312875763369241806789887048730164389732783616365405870302958668036041988730109839241580834046577830114295644465176768264741347105095487790942476343191445150030197803949876173849326412124745371425005045676697718420099383238318102270859481624963430104398443959350698651849882468610889940167052081220760185180601783034181118577828936509755784120979565268841688648583931801384342369064754264523205710755036292044677734475547590081507685853974243111277314939861796046296310863179815583404091322793731633777391024780862838725256788452601923595254420618910122959410044569579815534612074597931416824942079839902493131660889731957573493494863941230934467456721942483721353621503049513001892478350403996032957919269744288708713839741182954230078356763162995898597487727333701436219980592162464692516976934030352503589907739220845172808239384474750549874197980128172253206890105792565181103968763646411830123213773197702753448738160736326917848895052208042113168854669307680560059726891609896252114548610220907723623399229466653823531146525335399376946133200548305711202790385310555115122716895809023523576586927888180002733790836836641513887562942534682625363753332795733526435996954057961165633513871601952980785041978382997314966345529701460618682175437111212867762010720242432147218967388579874145164044636433069990125997227390288333291978655381244678501680348565905103614268289751362602217263031561558379860799125075420748522305514967328968817056128242680079176665166969351647442002924527715173678830836965171554931177609274301250280327278073067629610795100644343880587154108100672379609541498190021543543427064738860182644640789249503545666919359263789251713240248945539527083718180126723451096044074549585151034810679628823924419057689034984766813496919136139115743112477856609469825453557111326633640188489510667675189483962655248802243880161068497699127340909314699193675321876336582623388949863471175804373625867719651377513539908997854794939237880887835813970846987264917384472069706030880943715210422726377529492191660714210335549703477954626842734445161254642958639705329893697777076390669616233123254809180095052778595071363156532627224483019730771247211992982541313179369797326178269536824983080599875384503591983300968681547396153173080100731531225740081082788718559231658487219440473895875724538788626261367113225202152851510028970833003293602180864498802163880926710244029234216366054837209050099016198844286169571100146014383101399306060315517050409317364225430998661766122125954583862009190010895755974103715492675439256217479357360790622442133682393067978268817814151457318380442033448126033428360854028531319224668061568445100315239259755786607195635964335955452942088824640146254254479832298334745892444043389636707846314329160279097801785937357443516969086437915156844044778991072069284806593873701948926552087658531411503264389918416765172270057380525670838834449399238989643066370858322467953603651701809213841524011039540887352614507302636659116128284266023243271189232481678143448211148679193219388076207272769337670432544634100638808194379454929231796182070498756592907986728584685162608967508388295632240953944875720653566605475239796951777515646280337088704537499232491790981085752240297631193232450644656781623617679204667790884141594814416392448196154808548847603952659376324559007789647225132854555819374852303623525600416715291757302167400229692048449777032019692706046143761989311566864103093645289016916338936302358110167793956449513250739498692716592277734144845217154904943432714007607724419177981802449011861664418726699826235209288967767373265411395169781837403874506701477049512549387957496617803952676636696538765260818335971739282333111780240350183538498242731209815038423438055882310124129284978511561601914983156466678667315092609532036403176830063135948517017395214377141075877541219355537571068331772939271477561700772655816401046119369856444139630440032042470661270202645455483712234637271152231697292818666834939849978630012079627152701168311986199067417501618831278751540599157953741650411015547194591206393578111728469241070953577777722071341970705174696453426968822381976344798229244681027969179309189689439255295045976845840241619966661447596615220014912515027752634052810500407220820445892543168236295116227564863860350243765355361748040852702739361347400522988463219517632249735050357997086300047350632608624545706998805093790674605721453454487558530569089645265383988994558487186404488516286566839337659465772778511551624942159253330490841758678319542194534857381298553194304492580796570479911718747161585223720144427694727514870192103267779764111814809747538064026554484469914301582626139271611689817090863819814818510288049642437746650704853455508546066506099561399589740922342492381889743075226133532342345678878766471300871269645031366564268654696762922983889169882988180717096973724285503008656290752646922460244287695538868488573076841500781862838878915222492103703705256336906291944356966172168176355217190860784686479066574734798008152665418374917931989691845259798823744021995221742912021276152199420119523076255870327728616287869190197828353846891511808)
            else
              if y<33 then
                (6387271250103973881545777084042539239255257319675532261552808462431087654191176777545157950720713960269305641021519976978123006008071050422347168031985047582094351781652609796349228336215118522706501327544583453302733982749329109341856442747649491726948396594958662315290779067900243845582369717743841916907133373415924080328392532723144520268291172921075020590231524623655982145502407583293074443658039766604835709378688188416, 658335643703167779461816926253105556781700803631047543360175611487632743808892511368769422866525575753082457805865958557311891480753949354657447551497971678597456180051474354845484133045228024621678868241361779001608341526823447467658938028646485311351012967218435470184113130676671589348177996741935112390815779668518867428555829292896280907473336829680063082346695178799480316139634856168376535042627013726059838198401491432066278777924556515310371619243344600751902108352314527292422009942507870829116515936539965703357142649852962923024460531201395438004978723417816504250991751536704682833232637336130678209375521379583258316044426817756316552023807701074491653005453801267466369794901930241389290869386659243243295835511141815745018936767822588819656462844547092705157424921728236747339861551157662042322536783123050358795981692591103387505811500377735119841516607340488911483713760576584251922187876643212179710174095626881227561525259205056352874900137991125044281393729415123656169951009003746140185990188275015582685216152508171367842834541863974221085075584177628357956526034581233839732769289879116783291632753895743778161328268339714882971890589902774823965852267482228760207733289596805336435847772546675359822880538313805208365312611123476902885044290222140548005155993026425263401611480768911582323460534497893082483609829311248197517619309623534346180785836655348381493807532625003512532359149089647152663405890842924483874110242146993487954015546454080443672529324521740511962737310228878430495704184235869129909154838696876636885765423778553606496595756752237816143159550812067481476478244051384332774265401645736829169110963138481286976465205480458878643731567203797587020509535810519384308392752696625355357323153149455998052583246638037210183822761389326158775052385207296221084430328522958628568946546518686367424778884457321810870936820778105951707582639404389181589130322374218256925443204197602988734850730765151280937612563591519359223094170822182659548522360870454836187192635379400487615073228473829460805611688151069129945073872386430140495619822740083736386796100803352728716571377847823330392416515012654413220222670217295427778958186724291416090783825017763808847208529322464821295511150980992520870539033550438399466415580734297705144404253460759028622650693184821184226960105085100785496828847829000680043894125947760590222195635680277202414772939668131851280421285606354354056672598956994305532002809407125400987880533743782737458806832636001712828741303691940099617168444336862890406222617455635530095779608360384429315122116219574077570325676286696950254252269863231348724028923604953298421842974902536080387787521295374979175933312355882673226570037894408975725942240508108804121665153317832384727613097906271042195359792417836113830567518904051689784239706741300691213963306535355071795701789477160657978837056202510684465410038493094048907237203786250698474661769942832770792957270571170229302489539882806957767512533435362769777021231901552198621617093966568476261862474161331548490100135251284786518495224011095431800297587281732479846564047705688741265420007603305964858746978691149298226044336239575491597238194049960059146058158767147278481100502042826621341399175654422790037305731849372894634627272917655750306004284386676616604970729009124608209495863596853666040602597602684394693509232487529019162168396286198166234316598889488793595017247617328137959773242632701203613962503878685632723841199569601447346053693640459935257208540211754301444852754599457368119915889414892989271428752554393075355161371768270528251213709021881871034550621709950917288117743587324605761677161729458767425062577000771427124812755752176808644817275110274625295546208154441988964084799663028616502218907638948087132401603993465972552150286747903189602368362436961858234575989544458615546451002183144500759616490581691714644925418236310293394976150354867369913068282999895748125067146168480972554385007331204221335971890298869999556885190086554279942961150121759689672225176781289121093773193286720326523848651087274640467483482306719563540081641495321327592347681797075717665983463621986606501186818412207362277937827420860520723996751535888028466168994589147067887504585872394292896555376513441278368872276354147710613582129763581485735200989094874171785610364106024926399859173423373514294210695863215163346441667259157001059702279890927448660280601294261603039822048408777325611316488449390131223769418541590230474224233699296949471359776324794531699744790356510919307498957606980499891452568881231584886893883901921160896302729586714047355704616063534638686455751420297520911481652282864161659590517356848395428017350257134228366249653673122458083787992264936244339455058568726461124662016953319109717684063026560928416974968737843408747325898935270821761049188255380963113350700963615348376981640162035743086469406697557804246920142280520192983091554217970939156207317929951312553207044097520199156345736865793536887888684341356875749605006798417550751096378303541811083902892418320135358257124756893091468440783652047269600695186450730731043053788949444406135374088880170594006643634021728816456230730153967781358216557599647982620775503687445507232465275087168741521988572499795769184240478994472681834345384199449725482213762585560008978983089838404033373231748293253811000885900007516170219732309450251139145508941452042879588762839179752050425854388770871810275233969374327216028183612301956990496197358969290484140107547820576662987134023795077836928688451876012072507706112348543617457753867549556989276055518040524110483665733352246440736617565792482910716448584371589015784885645885050947468265804096289446033206667565446636368715082061483077231912402672130698613396388964380990936130261717474527130413019123542012270152924690774575151545345392610892997638000833743446430456019973216903403475422678069044730441752839315237326012639712294782132507614396139620042018869543905829061759246439818362702589570580606148120377963851270061393571680302736665422000118300760140670553113678163225469557740109506962097250340613885109717607152463575439167910564925628343314608884809968954095285937781017447107886939279095193358115223656061828301116509437808408750417632875153843071507301110568929169390584956583158241154606570012356803494275510550511377447091480595329012064609018578021119002418313720343160168780847649635660594236166872371857111477146531845805966762202611821551728918229837199946593493588911226829345307430057164803417243859919613358377614269052006252709721439559245824275755146111980168544186829490297440784862926522925857537257379437270643101169277609588719522522712106030808211844367399536065720800669088453803466095099560377386545269270012171655274997354563256184305384457599267992133555538572031063353623677030702299398578479065014857317547504346429187387202332376120237842881664410190214364562721507317388342151740960450474020662190438867144535661508436916780458571228245216824943949889562562322672441567595612649794639495168)
              else
                (66214170952420306342590058577574567788224064302047729516929005349831535787456233275057285572521437488871432630807955279050628255350118742293370613213497125731151482213939701937457705867435227504996461629678125664346042980518511008195928236550990171040073920213450810983532483717613263997433114604121203221158682903354997231058906840009963784179133849242691341113428542832253802780703270736976539920669698148994913254950304138259119074312192, 261526416148653967088893772149491782235239918119410477682711754947820651668780239527571940143159843245444841488760308767630818013184471468859202150829118677059642424244397252190329490008767318127912333300266457171253099549246446363804969978480017726643334827818509852773900911575037567163903760418495535328160541441419772610700363660419961129289169113828947652169407057621126355152164430462334470211124871836142372412340187620118364082621091272539617941535186966749954101072575859735018107667668188352633521703141669739190193662593633643419867061984858117181551067139164313155056721599723146377347990692870318615504454337745986954309873247924901518690853049217508534109762618324920125774073117025416406033498547972817724848442809033331164109832391129945467293652299628823499225095496198954493574449327167115210949387908150942390540547003058405151408238158948484267816245615395270845896459536663175143505213883166825438674605508320688297556789233064575198695440226279614141043758513317256059831125379241496338931341697661619622209580708702255331401983588542830518130806175402288076872420576744187822736531365707359982386615037762394327642191018893404200291730560979142990035074286256596569734365767142873080600685056313366630368487854478149717777712833913596935022660934277743898415883665579391370424705687836305868173938938274101561766721069355211381386884784835215388087538295907445431703703880399477359418882128518403497732276582414246053793784736511159422379342029157518181192363666501372273086086494783239222893657518593111956808406842844182331909515494751808861876759686642599328276434672695416047977489998035925366811354453937034002538412885862760344789045106219625096212901002694299619585312505237234969041129321569170802566522579218971754698599644156032145583225984647916495813611935353469997940328617513150679687341925528321110562004576094160009314190367533412443026657584292965644190245607674129999370013023331591459378908344542243501723799014369038064760660473228227577100462732844071449526639159033919609510540792544273601541168235818896746874574660309462762910232275538240250166015617601539528827453426040331471400248847995311157256029670396912605125542258230308349514836617967465672268616646720652700674223554503891358858300716296274769756193287493912413134241521663480346596871169693327301717125258157069998389238842523726430362734092136891831610940001072471876850938470454387386079033431014704612815537353212651849247813484360000834325636742445533923394591362085473306549634395010901976320096426191940231819030916956715296436655080246516284661059374739129169872105400737256775624901195669407494452267620132629828824771213114020400417867099864803062269458981810487680970830361290927059030616311678630762714495084222105101521195924652040005568906881140323329685481276548427779298568889981840316076844403944577925782687048108693929337170405311797635944324454441201587505184803636313596334439290000614421016851390777950373409990639933238438035308949219812320521323770477619351352561567333954704562310843685074644925472648723359613254756558601165156162494037388026007728033804985102318513663994644279035753143451898656854513720379012122572889139505249915518624294018456888209881462237286254675998035344890078877416092802105601498598764040523102514153864095859001546925290189677658063777300511989910833876380543463721372356315800712538143652128553779207515066378876545055695735937964039787930197335203244319184554082278008177786649837959881239082424820767621453595998345428844466991871272451370696581896183988999585689021751162426418507719338934918429070747124020074907205655727891406175407523143050588153698253128583886463963126230645304473638464530285893299907761324285074156494660207228947109181489810364276878490980942120523344590376127814647615308494248506376895807996555393267549001263671738531968692693201861099704652240834584434433252087539973663847145696283967733706755024015750541614494387467834725950662013310000539851383771065857058987756932844946341100641853924533921288962855568130435410840326631402837060634018195293692052800493122612842027283652206591277225966702714572729390465982955638714254040715466923638549516292809762747041165189965315584422551173399843341939090039828847592524222867135504938714538236472974237026063004777782423808663613670739154439343976429547775055732131202125981803811690346031640982547102574259062079031558649369062550765844755608817770747096376797455022194824219167177829723028101043857858880749851603918573070963583442075157788715685938067403478825460550214985583563302341225485279579241113780795981376212652674580994052979200601334640675430696319951548676704691161593172697473751429198644114147581278086679075163231133421839536563877337638663857282437255901287065885707516276528598982651188664886806028455991000057818581565439681886279823917505964821524999269790813556532971213554796707316989980258182960915797633866367319935323465074436169129275911789516369366580324254236381160250086793847191420859551004650842532328900654635982085437632997451684246083498599876995872120560676100790328674448622449670999843226471226488687091978036257722558804635157136367459388811582964058682043840861277234565772171485526328079115076584178364935745951319401988085196285061126533805126538148471891408614021434410319983826356332733542613894723199477522601542099699793937620380063494956886618248722506768376421123044583879674743643182974549325891410819820836602408924409682490442204273053939177266708333353727204789451159263162553071700891249934314795142295487670375259785357811408871279965016649504200843247112300261309741147400630817666671291188038927727307221593422008127789538966515144717886550288537087879540764354916574469605394809028045573453166947354096029322141376409503548190381906003561630676938455250567401053554389311957133269157774901903386829034993982971102070628689865411694217322132090661300377472136262194686528059221686374676297430885559525921128357296085677924978578803194733711626007156854996066678384461179315725035223205226810040994962672409163021776948542990497799546589911012563932959108263658466073006329671132069327499735656692024162054020653479879708069245853084741140654438688836676320889728221775911275784156190007178854336668770630497347127207736210015377379355776877832822843946138555503721727623551762796951038317358262092544730329059950648374046153845839047539216284545735512408869033720817045450327057891975624386749413589517924215404086537872653822014018372139582914522159894871332241425620652270946197439212096868058944984695823055445050206706781937365988488682707903283214874030117430249810641314878285858162662014576461806027224934318906174193830451922937977110152732596641560842604515712490077669022068714851834116661933804694936975071516398485801178489944082434722555872054448380951982148434879597858271025025661278638505869017018792961630592088619002485989800888961296587911919953242575197958570481142092457005278585245959361441465425522066034407472847605407328153139191775322425612798805760882104516671210837580977613348488981485717553152)
  else
    if y<51 then
      if y<42 then
        if y<38 then
          if y<36 then
            if y<35 then
              (653543067898672613418490333630776663697318105153100445350798092852583058976383535223251990724510293254115665424949340903583482392034212262080112618186298696957069305975023988551471039952882986156450314536678360314380778239051469788054888024253241287828279567313481178974141686683655312661616868490091144618475982033943990598146114223138719994769242032830871598292667564457309996310047805019400245286072649807471211616438615552111554396212635294543642624, 121005193012997472899935068952683331996286709444279933815954129560437295592491164425020817153132712588168639419374473032419222008599985895138353084173357245186904111815508888247200239641673681082946661841820050518706361402098622168117510636603855332253311735471942524758262487784879849117252258542585135671347140293014288225833079713531537943972337464723991720114572992650198440201529516886663114747725561195273288221094497118552190467240832374990313551081435471482140334043720721561186578740544268432757736430658915874930642988731162420429677222290999066941010224724400141390786833466465418467151481609235612916876338971485933531533400112231213074308405248200955180866428610561186325492996074556964899768007814341731109318331563054701578221005399553164152963630394948470475102959318633219821875278290058211917825623657889650041811036321397659231004939115649398201149134642678682160529627470032406220567324473935274651009607110413656981643625795895131371402476381789234514195315656996068031969134620988606679759753243254689407980064030910081016249465587193784559502679411290914185517989224207489938202519899198549577052434708901522718028121442415157006160382226462816350894979278768404705542353046333551958943124237411280147168042919513652434877600173062855567220422218058746551229479066299624314953328699799644085139209937871454786794264486553605945133301477687873695310441334316250370942632092573161410365855916052924143770675848967889373368209148984979583812985165731715303536290989011608414326721108171772387923876080764389067513263862362025595814951386110948104679349735083616997778226367997454047916301906532603907302855046441322395593384498620449294924349306172026083747172138360769731734111284349971421014288523819960306755202502826307533578889426499891373145119749674563426711278446377019461353012859065957115440627987744183429191521162457537761217429370303944302364157034974565316959756847468600234623839956873153739572633996832707416690963884286763253056315022840844655960200409791606684853724017401250065473404152078232403945078414918268515087440363099164155836293295252872737257304826270769535386924785008299884383695944873987687021426802217788625429474528764081491748313068860586954424262068480857282452460416398630532162876289986344479157112140928856124697691845631516416441319627253920452970167789749949722847349587170874319769061505914997624893131730765129199313165507633787364681371820381155689287849785151382778247792966662218479154010710243734765113577761001506676347985804314201381939577847074246542636235244807367220161736786238341566047484763707784153375821052561294739736095415599543055068965640360437021437161825019497228377511450081102012554822453520422000109928305718880561005293651370323094774905389012342813992621844725717611519476922933404879385999918824029655647952983923679051102106139258394568218967254030292560725133782073720319403221029708340785417624758459409037614001021932724547964313934008277139717161393724906439372818902936600855259200720678453751086854604912373662963853650514032832947939192946978379272485486095194454877724681652942022894125686379852125655510193961624288310490409629046537106100136661419626809527402070602998356204237665246811318729619785132304370496482702686703707073094476298865100520547345470249558411662376165257980454480868636855686270079479106617296047859622888315367210986548958451697627711608403283187265047640060049691186513492424835081468173707081431029866866940449781864622684360012669220802284147078567916083211182270370963801361781245691156169565368874579943629992368878301776979261506847592007367690327239734373291487027540917544070422927063158718237273092654217665676498522090885837220736272054971207478521129153918055505913477476985674454675659229446645542863200736039097365665648862792253147878892547464158904995426885301874836899126904169351969386089883898525880660215461863468436084864760316541025302673907822790999244030212613282066068636498953678017868978684164072665730801845354309206448161237679893927515024165163322098592030800872005004840543996811965101669312292153336124425194021772411408061030255151048832870615294111130308543990313509918069921725986731045725317173041506994456465481701185497299884448928721113624738312589021977665601540637564859286444928111772918060159796605159435551948647552767048418566845187403559233581646632547832814673686364090931346834646439406794225632317594740225735445893095986159443637615567075217885845956009956109544358776520048029935497332098139815516479963471927405506311628915144717802907098656485187694405828477375177753268134383206376229293371124901651666894137384554662513621870394257734657303894379543320022711906536149572727335945918043939720006137245258967079350847623502738862289177758276896854532986948357591543244725649485597610303194239111065935476617295753846345125605933514618420455616917359224814278649998799034011372320287062830188420153684477161467769935832251821993157799007864791841514231753887214520725438134749231744110054450867045167665661376603370204162418715364546147939454261966526998823839325533484813446488218346027063050112330079110091088754872075402979896187019154096000168381956001289707719656013237514927015524132547739390986095572049040407730308436523272466244179867943558220534957575422178099022538381606282479965983439934921281900867751931612179110759109125152028863754298860274074993702150894437114183752180856925812459197845739879765421527693756421424409199381013850764865141100611300597998114559986205272231806377776382603675104806819224556684347946218771902436555613551111813737818576846212827341662664392633426652223498797220697025686496560089783016171962185418236241552834393444579335307459769045942334843311043296625606467710409597850599044329124208226051160293100363775769970804237424784800802252284749661699322557968027098023167005096775287431868149759874614046997389462629703545069036577447811731792009422208121317131780812499754430546981183589060432475888063898602846610477498233487431538977642168865380172432967371249607708998239257898607197874881056977052677454275621262470152351619307737948286974487241763382613763028265119230880188414465855733440189635700130834335716980767190203282543059648925819409654287986224564591731693132755155002081050547799099802763737598447521989654451753042193892017078510759530754053687116541081377660581466120200354121406113818213826137235625642002318025106199760901405437426658545073003117406217483998613787538227961915722989928969391478818994083248554692005879024901970686756938929354712078865056954281019364337881365008862824616995877289313283230467770748019280413633729939807419209919941396234414078307149565573466188648149195912626310493680537544231218825829126404397002687037359292635965212143273346709834703836158228506153055345299163065516615248346565718279634812644685709354415483418207124476953917969136248452753804795229616446417692941771896741393421804366010359945839563008451943558965760573097695840087930032572957535478342732619482466811727296135650411094998397184848061363189935170275986175240368330513898021096987632912065783022123743548678381399438326770620392187152786087079431470134629758789054780553713535577045141183334476320639475330213589784128590638498173197032214538045734487191331330494508848754533100978660286783233134919958087719021062717998819567222542663675201760058591664743206237260911484696124673643044252066770055165698686912728675030614755435405935526134913506523977496227626735426935721157749218213564311328885967024465541422734573677472210032005442706307442402651509027187339223322722220377867707783358309788690493562446438344598922828399775068685399922500877176057593038735538623109543921015991247831890384282237069872762046458135212175449984265570121296600276281659057727370273579840)
            else
              (66324187897042281485992498629341014782716927154992896089342241850954175008539612490742343091809345359675899705417214127768474437505096880329217638451885441556442981026142468371829328086591168183549733742137552832115928915979422218861562643569087165736952806269472402636784062580867214975617719690177332531248651233772018323836650205445012460399863765012024527378070343564907933895984912591863980354266745899470138291423197632373232565747712, 112280134149549718279521244724824502424678876283098337415430729433425999681079918769497164495111326299164815074511375310416748756769983431587910657171150426351197020510360385971878812784493886617776320682434702901773365212819856276036729734345067154173908136896073298057095732886211730396788451895208966663861947735697090075982369575603038504036329607611538005564386054884540924497708599761912192342062687163841669149611683564544721577916680607156002449352675997289060605845420708949417194346747082773153792835623329076119977026684858526148994177826488785298149497892722742680721840443644326715067107158115740416009162367605850319837487464409649309498484633392034240076465942269561777119913255086019477989360598557995362075917102105022899049313000944323814273548397407776341420767236791119530149698219779901215722526427630777115821463397660434244235600279239030059698066359687075708444522079777516048605287455867855566330133885714427908729644129583977548806044925331871351207894332998032929275175994962894757743648346554322774822220212642622920432495977460075806995599326467528540749418618855913385849397022588830962342909154078265160127129678741234986013625940697150067492246770949457925078916624344440563684678524269441389434326561034008412703497926729820944957477354912878611319536692661073838187319727528355666697449397457793895268196244360137773819992416490061942819143868369679197955277141262711910297625158935551449360751983577304500063608585609321400259596446712715126939978370885137231491963496994178980098398829672726587283210690174879098055526552073270404537663030611521146957764200964957010354355367326709115344342257303036235753554184273846682249180718084611161685442102092390972593555312953236132357647771597612926739063085938948004986956193882282275489562960394088953479905085102358708498846682288474476349400553390560373615470243543874364647024673058852218973165888244354169909779035882356881245063056768021877109003271661722642034024428591431948897690059349320819403537370442604195043304101399455164934427372082492405978063597408524768492791681074463831818835894087892864121675497420941982913106093980123327055400021667529362257743387290840452252043676720315567331575298949147374231136794151627721303297266731639691580943164690520665557094103393557647891649201398972592205857673944784334299231848343887877203757506767483809245145547940951317520005236452630782952444999209347751412789709265777305571730863558867482918734337935939486867272869962946991556929109258350079649125320733780349909528610660936748350900525525274983028934009561566472679170430727692903491604839775948560169251533056072279523336374205842203360702979424884639317925796236840811560859590895576953879284029733003866112129321050258440577521590589347871067468066363430152172446684854413845085809011344276342900893289703496620544601845710832091215551249108930837573191394311714127787837411158571912956533756153902886841236254028216905410173565622145466426599314925329539988949946991680923859665022448031020699245121523581480320690873458582663442175442538064962059394707322979011166873988365051676671662545405361171734927738501118599380074089343274192532055321239503647181188310419644374379064338254734913501964027342859969603487130108505466858144550151126152841180979067585907210289970580005092766074456902041878042230298494806821715142108527098497586317455294801815003923588595377697153965232335293160430043526751984294560652613102499861015625410886588475500527451112440483378684692217440555163311113752413837840079947440383731281462918701817699602265087266472600107223328572752568632095195953035418148366990370320405810298999769636437797455309287739578908115491181527785223214545703740144457744299865201848412598403599976127631829756672800558332063621011910461720347784034166761364516239254209557325169611015861474915180692663636241981744768881218854700264103225502093000743534228437787121354338288547631250717106691644048172769917807914087892160673202892425027471350322111493186737643465635489228893733360661425707022584867552478656236390869930841604483236500782952363040295050063087329885567903307768371165555169168691136832459159639949057470433582082435534782671382077081674813629786300051966353167241062538054599937191617195483756348660960615984214397643475810145455748946645811364906630735629518431969824492433073906604401941847847771767848082517044332304287448000774341490546057407850836250219020505809742991743763925388114063691235173590670954779601058131637756162052153369745843789185111966626897197612116494035609091683456002886936456281992988649204355142634564219833849085813842558868509403647074250930821562507737606689771292426941351558676894974681675316247649060607126178001616758381279811867031628722741495842383433089696163521314892454041695156393695946186919395277159496896430616957144182167586093824647874356287721635466771319096018165062013012955093296654138691786464937829205049535805697360282674621544724968819101074221676067842133850876738296531543882577969576204402485773358502504602756854698174152227087883887480335029567324482889358662723686250032534311394957767778022723304790811924428254900680226731686589680682111879616448716315569149299305703642709340569625343034131230609265078427723111978210485427530974314976515193453268228582777635414339190469719578351982776165675584638442615192045242693868697368371718907779688000384451195744795201467866232518796585931285899469904606550647395778377907910721623469980884966923113309238198749040088270580125034581818927964289935387593981606426841901745095406158271238701013044011511013550389690787828398426285230033167906649496754072790957379633899328991674539929383348383246296422107377244017331504997492037397249231811698427920112014938788500232163011654500574765181596243362310228427990160575941494056918392818036628519170173708924755472186654721381597849455736329986801730257893894774609519120368953030733370149351582033518771832123608394457331339113776786181527963192976741351075415355331179704692850933294076026472417670152594880985934063509211164096228792698101813581351714226635773474807332185708576658118203815673730674911678310523724482355109921161265465711174833650762570862101755885160246631668115319184504317226647546603660066651964933522513758147084428901695806441452592220091898105634613111165098097774218899804893001244098578113568074292576164818958156960045110934)
          else
            if y<37 then
              (8446845517794577745987769198884272332454104362214036137112425651158917620433902103311504354527288982177670764585956687371390591942282727274423344868247705168567741150547336988317529852212911956541465044875626818485394962284444149990637804448845955425047507153391947654639601328499795203752693588390463659238930260432118408540636399324993914848185218425509269987584759395624005363242879872570363640288436404379912977395593117696, 194541663570066134963646211492118076801007593756191861597463607320445451111064379071212351309351546604053693490268389476620793646122344328971411807026798518421282811002371694264810996371469174266824851256489055019704123120225085446153723093210957002674107016235306940622909184651394456799025877266071981149868965286890155116709305446430817444914335463470192876370756746759720376008616781763732620073372784042313779454932521505809764723695230838572452717004880722097856052931100410385094294551903296527735918068209322424558432439312466952424173070343342859696069163356236496569720672527576088388222318800412135186312059905091875367733976644400242070663444299264560054202889201704386583822273506839342501181784458560389780236004712854113113165372274226515379397102618702665936995158742430265952281981769204196624336031162211712386388048862599843338374945662565625296641520009278499335244471339629802834341812750841105514170585332457848853292274341533054479403264643331366301518641700568832348854959009360557692814296673612728218082712956603398581870498936648117796184388351356829145475814595918908663410754823811005565231526884298359234887482821337174354235142001761165445199591635519796141717062728030546533833220549447368541501626276926862694086936082583180857450998669976349951006324538147024303559739770770653537726377463338883632725368300005801427779418508923382435673827819624436860421348945181431321094332722127073930888304625311637561861004946550129217230498909412054021172808429578519908692797858254911215331431921512250221817716641274696378476782173998348534629657238714627611559170783218557733547031496390435297205636105022746737247255740437915024670805654352806012636469498751527183812471394617333119299377080678365492314559400797142815258773238687589440762715164690200721865819972347635312199253358089950879852306812480875235573068774094064993814466909572324709415673918049779995401838243779364743098487624830787421057385113180226245742702049351110662075072443705757310250706917218885151235726996796553804279780929261367094755443431924384528395921071330127135253929448769580271953863501302369232633749156994915682847906412693843816547825984590589917893958319391081053903750293012342758148694825616132541108933603805413106287400114981666117836803511552480983252721131359600113304188021415439048989406334639080293553804914131982122344592782055201559281137745348974124803239623527869779512014904102437422518771688637314677753243059484160416787581081459047647707492194410170605527561204725909227186827970625993934426266610695376089600181635751634546812018255710420753998173535419317531371819293826451076452422825494085935728207543030878625653601910793923852175154614874292482328815184542989504259233924242576202441022876196998669479168037894606441641793352170795365253876241365452961439892699449721402302919327005547402713382151895947374081728686280739300619803158196569083799536637159429217058758484886944409749391956080998560719667917265781203477293368444951822771801057507093831747290270597709178334926705403319901863001971692112852016311117202671646073791430379103630150896508315185767218464752408819787129296775390241122393764138732422294432716602633229962190994637207153283802014408655268986437744493791060925123349766945769605602996396168409432115520994697876803270164567249013633475142689679022628568663708170433170207457751951393228666902204995208605392781773892292743097232038057484736638677010131819626301177951882741968751786255973360779712064730066951316810394323987921992311968220822575979018690469565444620894249755939332287273885421385335935127266404973347020687396833245623393599387179399751613092604006686622860018865678835626067313399213925247394104851596483293266844843877494173732870728994234039190816861098636420175407936641968518065460282572656842283151704249616346261844039343935710071374241298363551811750355895840844038939604635806454508547207653568052323743211103156103953690656775480133183558448461504546199923855093147484778018498101059964315775570026668227913569182575534900459857437215831166137941865717956521508020643315711892416421683905603316352598292129854572869951180837857902204659805823812122776627537799185789109702862419675966163884771879403067337171737663783966738653111234691471285381356946010933051597463132504199325412323785543864082676342997827948449825004694573105792862087502910372116417669910130337275408709586987070810593252515032386195494397933850102523680094990019088197897441538460680737336953878066386050815789931132358335399974525495716637184052791390466446310652832086153137861996036308920533494102983197811404224889404050979491760147360560527672447279510740388005908976688527014728658442353889848182429964502944053275232415758234503739782616765915182129105699921120252450872032112701647601881662426663438584340145912518869486991190641705869327968206011480850704470335644649734512276392629880995289490526081868209328739040151512922395757670073337681686969376667572998887114087134415533913102072840036073754883318765098618948602520507189115688289673566406471010866477245018092437693690893528979775544653984052034802198557823542174059798637655138378638392055070758039340879789954931822347561878992399926657272294874721202052863746084105795601967138576732291109710919874942050388894103505959918048160787887360029448003167984361160805577671507125905853466671836633438974923552086034411835490358026248712439878871104787656528671452856998380033071908726723029585930412361144336453854808253607436916966004328118505088935536049251900110049820236835301430412997858951243444013306130348050430240401164134253194518282891799852851489825110279946762361141588408330025271168374564543962285332369332585064334238979108890380316999133788114289628074412592433728447414568652020736068042530771906814040533237903428874627267096394284749049308308103463246319028108997512728522392693363991874474713370541998234750205077230568923554383872891737811633392973284268898873239823487168045452660476485461021913782738522133097354378525733048824982983313315006161200174665692474904200745740767054142)
            else
              (934526412625636556038633179870265394192155747609947247588243806844292203793355778430354416290639117855642140910508733157713253111611681283773765607978798530812978617554083639799996560934026794342381297737881348949967969299324815458637960141461161262067860975443794521780075841905021586398060420959281287050094030534612592702295208565202313650246336766932771415890520006475547457957505616412758971833281565807476736, 2675252250488321450580370880861862467366054869232218588331181183903538021169139908377038155224929053673618047931201563323453720217678417582674548725193304682695428322563741756390387992383869563551117695484912607785843527086073730763680973446516793233434574379710724319003727897057064510919198929599836307205429189092457973116438113569402374712607243209476835608798815977174463135977434070429286928561460463872370212613038203178905356302511465120242036322676425265582462826587184616330585273984934407471151729363028289869137495405041619022212293477729008845918669623762988291659944266996500023415852514921235599225924601369403276931848816542712499685507239594116044036626379485780844166979571733665651249673558381994823179457665430922511010763786199877443507283166636828670998090800672327368181745847112070686511000115876612019154084543318559618138416420434574588503468356114269691983862956610419733803236695302499816689529688259596419025966495157054622122812053298224468805274043137760614782149374961992696021875371924459673444433364339048822256977551611309179881122500208952937202706305849718514623741553129569653015325923042880614972619188300933986712820800622127624598782757812092319774953016863472972576790268422045650527801503662758029888537735035145726364912298187542871300502178938230872631070983203037364030523516546433974766459433001723003331693977727670198742488752078716466260837844882777620346072910970450745465398271148956920902926581389088134677188994229134110478349060927466634492495368440322083948659575773100893059623543052258712575680329476825398884524496248984037684084165234440094846547294607702052613782690358170156844294418260505494228182475238828715313647499054411958746551071266455978792163181494091203835834006381647422548118794728339044766507520636021202299538584509475229334417591889852011522662063791212834561238155383546188166783411496671516307231304684249278675653833238518996854304400764583440914872332966825165657592137421524780984553529865781601599240262762577853210260447448752155707266054641514857292871442931715075818451377835639398500731546620799611331095089403997310668264417974225069967147347964052227833740514836545572056891067771247892288392114423560112046845527794811295855634194501686744045539333974899449607772246937662089814132860114588313122359292706011130374992820545496983407226132528469101678941742336051850145800791233823886247323250367707995473863099202231817083335520816099643556344208345075370804198092277355455705207738495267322252633555226348810865785251990383581677624716948250546763812193607036665883097860178967537352631464353209154810398607192397040577793847363278332437462901169459249661071772032627656458733641152579985008765596788068800329581864445747475102733950955983081117640776255936309884918895251662719608492139529303961731915657372974584747608200385044795185984938793001458553083109930377804298955879924088754946732598187523270907061999492523505266969640406720829696420981806941481194125799943315808225434010529297855089316239563397046311166574221221456865837295379326522092244516225084439495476366161535339195776996425300350780061455764941591239085455644890294692312838395403037765128685693810994891949428815824543891745642030880913637732551704116654837304717412439582290404049250455422461006464272984006193249511811209401064824704277619437643986904967661145564882482183266114694894389358925065152609607774223554893457794327629647765986518012124829633991052395523096319265670538834360088487989542303374020984964891398603551353342610641822903812905740207698466579051253139838619717873215927965105026271998506106425927290142018030372077401934956227340240457444418708576099870503084528183281071278975461296569671355473354350853985531693209327960697697229904676697187485336433868114951458569340211964529358401630982348329607402096559456207192404790281555526228928685477830836783059933754998056336971438968417000683839637043844872467691145532449449415952159313869106465670807052545591207880013555955008657075988903408057939868313044028292715797716393067747356201342429411330695863800280789571043205674944320978169159875621365822051025628324743823211715487015756686607104361050067259189183924826943129821935093721052072156268998800766402018758714770407724814353807402798239321826919543262445340684662662129663614254134551860135100385149655677143396160525746985950193925233244859482897901832995888568399720074873489581083109311297675695036261002928067335596977237658232120310207518769375377939314488056496830658776824923646216186914493658832573742502684321526758685138355239053700222634536096728805794976481941813985668992457265397880897991081929195391553237664280330149913860507054131567392129343637451832520244357523209615684356431505032453337525720492480438227712633404242683565840617801333950694348851282741876845347859566567439457091103572660250829755147741535494702595341274677655532734013398913905301417082800493229244842909798830965111532895034697938882144955331234052885333907542322017317598917275783414516820075446443812776064463601578779974769231512181759528253928738795660869574913461222970427914868967063392544390850656602491782135468547717347334398180317736190020278161115164829527573966898507231397853675043679279180904428116002949218648704020222686358494617168922840458499761567670606578913513357603746213457039309239457110156645622168593337166088189357236946695032851097028926058687408873869897624626951139696123327336550506075915819524987399866509347163537410079395582612467020841089219631005091833640622897754766435108513624396713284709813205381502297305932666454311882796368937645965437634273940733215480493324757834958528845716494601908348321989395489709823437366318750082059123283143959922411269020750233448529953875223479315715359365958789939814)
        else
          if y<40 then
            if y<39 then
              (100384213245988591786381146566686371670193491410169490496086610721834028896016372067661144487207913064082062907563034685245208303163402147202315854224678123768855900761220136937889682515069972968889042020985461243686552143010244440569291850061708296938946887604736985854968418779247053313647765935765141142608663959942327695761573488920717237804722832000658120662524363066799517483240768558556130705408, 631558314514838986720292505701787231907094560119893495378229660886263233904345189301943296664533203035665504241330535180835027620055192985837963481889083369995307936275846761486501135030977338540048772298551652788326743566239636140561939695814809631188278691525350075160122373301511545999846461950152165514601040654873341875009410074511356018386238026464600507610672334368347707241012049520281793267456126256792716922445634638615148468145233001684831863866491299891211575417335639244195401094276416692302807114738487561362437129072221345575479075273860576192843863711756487752572390070763832459441073496619100726604836279717635624438933101316716836415597487576887167579437426189278722732892373224399142348683456840361619019830424582601843321672876018088331840757129021323746979210553034875870666916233644430883283506533716632186619229219989523834708628708924617040694175773796382100787268391821642445640730212179273796541629430405707954774417756113132633253063074278989495988591139654663870475268709839308299907748946343315172048803320419368673101444936026342921006602094248767168042758058246767719004381198670044264417931410365714767189247077149801523603297516310050327871571517346745299828056631224956680303160363959437286609325763106004331870034022245176048279543497751107360534022681364979716528572282831601846827294141780171616642423727362010833778031411049071336599749785554398934694608096326063686333973046657619515573817279246611297459680015146628585698899393548440800990530369925730594479157445580683246783372674597435930827100727803754028053602090889749611740144385262697196836967965858459129746262630998852495823200422670652067744852594457673287271332459049158350936653961843027875095996235366561340120434957029328580249872036438880444268723235949200729828249161118135272597843525923224418395255437511009667881583386303113215230380322431929620608053860056729409641318776562291430500315131498504705576407136475285781749031499444974453791031082910922551075294506488275813025476665608092298020349103899356779594214586999507447379400995489255353269838208932626995440579546287251695972321246702110623138685703749481871203610996853538242059262832418714229250048371782408828776869535726466987512742318941807740475775709533029042016991815089924944491155161451387237336180161557036221698145700215655110996260324431963475905962297749683950511422427256178152227083560738455112446710510080549939562222216832837910749597606072658722318701556345785632584036436274181833793880030049890453297932032832228861368098140425200753393673767045152032266718776814264504723980836467761101204090888473122266580333510352532149288117817177622060870400606033942183454998101023496620977764620152854424104670292776316505111951339749424504370486145371954544031451475014913816245152591175751666952157602227359030044841940911138796874723982377684724613655645671699240802264004465784285063712096376130183087384230535391349316345516416678540643185493045294753634411761728209950721449201558076332994688307471733363384490494821476932646391988810633327944262116123237640546962890470688537777266310356744711803224353733417960373604156619547470008805054842082901182244442197787408297448913136542870510465640016000208748054249951280348873872040443613642304153129951302821017831594881687096882616829991447711332634372551047172204485687984139076884081185153900637370364640937493462610319228102696989894962795254140378851964380019194936789967373740117643391411617181463711270853083843088573101415969216115241658283772695894068814487514750050447985427768053031507511427966398238998879571845265224413504209423678963625902417415168408792160473382995756797458186213744406352061597293413589363105556225109059731349831293321656890818570368590463197261868823988338047434898638278331323858879007361995566747575788900388987966466402957491251472132722020070488125089212703273749296498035014435137442997459472864407940996496278735714767907506799062515129522093038157487082637623619099042002440090939562462415197459362797027111537826179233633854233861476214690174428205594390106451632519369973101397220449768449940600205711759800268645767811926892925305480661366071885705929704605651643518155148090275826886082530853202981136370532887538937968113444087760487566276061488654789294870485159625742884066944957476245086368725752606753654369969261018191545310487505513892156103394268264194955008268523245711026584433262599895076520105112902116216399301469959247127412988418897338736169532979232643913686665409072286379106976832869335283491529735551966067924134063266279122828426901849383837056438671837117065404040145563608407899826004586434336599405899472723106251998950847838313585129327276062060995092626610695155945389490980884037345187988470567716386048694339251862563167793191987543990961074504493548551529788834513680735249710391651390531666701436120070650184845995557588513819067249657364071930173822232513885560726492757816858169276411462769557709540077767128574703129994695630361973509055458630152895412532068434634613110399844121218122807656935728459465759270809569723141600470083763841086916838590178299174869083922898370942782086180114369924579317418448113392788721986414381326910360235479603181821791745482420297581725142363443307511134709339183826192944877878130163253748884682106117832346178277295534263161760238250294517582020067035518433773207811715092197068614956195671674367408142610252089461875425800514248756275988411444255506935185965216228066372831624023744449052590575572147055504428254852026582679399772099716070704342793609218)
            else
              (11745416953139116578308354946714091252262267950455751931273896139510341700473044329258649532839188555803567078278764269765648611546502241044099373438031510365368642516010933640394243807637025599827999952309371909065679211832779283242043573674115403494351010917309145210002728646904217595636382847480763524107054638483619984375601689051760250833163841406835356009116403876941639013692866560, 141600886879096872704894889987700489715381773546079143488907328739457933083444785419459585363903655011879224651294277208896681615488457327211081419117196435859476477504623984212927802046381498947638486698178623238918354688753773301786517332939732462741439694702961610470791508935891866084452264504909640921087827110214433007208385567912261665768132405195645217097601757709500015432448594194869951569368644532658342478841203545522186740071975266803476556192344432123790284748366836223691760716780931016575252137892401985796019789575621152880279724985690468812020190148760314321786096933618146566207345079488131254300062881071253885112720363232421953918827209619961538294187954288864124707839061346181816740295518685128762392387914891825808671170259674392441316100699622247696773841319768162960489028670056563866335743515525786074083723495117020623581453154671358063460448347464682236449041838915290917618605470228837482467248098031379505524884956113215637181058172787088173011683710347354740727514540302169890343020105020821552058510598582356496025956231845615002620095022607188055399334185623410083640905778188065334679674637544578286878193787045595914315372692583388281870355598995630025793804293281502142029608472064202216129304936648522058981744124576424112124894776162106540516130690604371563627430383776797565493221464067470347278735239274105596759014106306861365362193026754999243981945906013272424100319521422258225089327930365616500145764033936523740257319326514219452418532169369711379993093382295132733386446029441061374415083345600126016231678559769611510722368793414335596541094796597604657267435820564040652587964964574332027665611416886273632329240123265526840388144223391403575149133310706902967186769472761464133566613236887247631607452772466394202127724243612022800068687464131536645295091456040661677815791366651915168085598867246915992129655030488729419495565135996377666780116601869781950044257797876915115431213669170874566182850067945096539386419550294646204621941715066103078992815323054075755928731403951030278997393298598496654638911570652650449767335571874483184779384857050449163357436587864994932409370989067083335514523129295535755697362118360091172605808638803979533238639209781744518307469333250482023090621217820864730051634816900097448886947293784543044128205476493349689677757705260583287094626599162566095863783975073031631601153827899619288036924258026208695497586002155842947504379291424041846582759807262226556434905643745224969803874185998249954318392226155802243676436793228788918869379468040676522757003737661395799919660397771613170050280736152897902381557007819650689287426234205918865614224744050619763484547157479235225003103146150571195632736146070940490965767772598782759193151367128063151432961588530487174614197291276753594905758089987188797123609454968235531142726564081594893908071067305811549715720969366353051223223903220263460019945184136996156469346101322670421054444992322747608228466135783142196492008015721831141789217647333210303584489465172544222769717404566403008628101888388513797128993316051792201747596910341677211658441741337908669289770955121128275040927529263397839695994626120183244107497556624208360337088761277933719192428180087459391402262041438855100942289774449206364767124728049020657100883004012778220093152530398622125043047230285430834393978053497437834442079789773736882047452235533726034576531936725447122884248236694710640311134850603898802295889838574072816412269927199329543644099803161441829010330994894250514538886776243085477665245062205804198939415709420009235380248173784189066607741896034914593676579116314087898860633572544729064300485220626223907345095289617934439102965950519763703637147466379238192947304413487654159350040599725239709334790031452267251081208933375828308422331605028355738331778907625214776490810375410262453206426381430238592311933907703573880031730749136793684209841540539547580570049677984075229641031976528773348477455976184036361435554554193293376952926455230456142092951415525351026631635166628635897699362275778817809244096886979178642570878392141754853101808762048258228193403935231022999701176192480982747493919360712311983666485598292017649408585490684607372147586190716154947159853029577914134793164603598634896711381008673418277162715193314877184578250543580325981001482922858472436128110802104900842127519891327689818480630346742232008487258661591050825367339171246461551371874468292275028959513554773341178984615990217464553384402302480411660087933513178904647410455606941435314158842387083606281397484984605147969556648616448847334134593279377754563643094585684276748180981196707347863460501948127491185192908518511517795621730329281818540541175064854570061559030363218505727044829847140112435774498086526791150929524461864370215730505859780200574141862126270940752246441107960308382874357207816137407298803825378589146343072027384570320680455720204728132338289493740054441396277564527798723220271585727229368082921293097236881356375711967900539491245774248140166414131032586463216595430550964950104998044491709179502832961832078132013042637161684490848743556102458208641909818531072839631323634673405241430326163)
          else
            if y<41 then
              (1334707724584231808248564313279817927318460790917988879577647517131091091703036659699621113407048026310838517072623071415252215949777016361655393447975109261112894447588614705149686129462384407762525558896081170000175258098817269348893040591465051376501829828019117882406111082694288142310207435869345744987483322312831601656557041007313079553853041523524228720234202352582656, 48537614941896043820177336375480833063990935752220426692877032355461936187288498512702220402051252522586709367061121715811449530782750894429579731443040031293047707604317363604132468930906536275056950958002806818941893515034310246357231202662029120955010391232168021238768807536540930967367742197416860349163515317018786330011738570703445110412856556753436817999346737001032694229672511489682238930142632759117451088282884427397467803994981331851353592728630718831338097494218655264652824923377380656674153714973310886351865319391642987726662578494651525094608257748908882694746816705432729468316233588195078333776193431278389148775032810141628303565861798816035025171096884801382184267264202078688003139978798993866064904168152046414390795519660302514121488035159669141652067207921863837035939449074458930080087189639959576610882967350589526969898283187157964843402861556254351536683628045254952421895113536081930559923755848618639413505676636480057353881063437962016899882540495270808102420631650438274229574328817587369231632673721934322166852982223650887182719473620524703005629857213578659154697865607607078247032729138087132625995117721150297000770801271532281577582965079166394327048310796333181477528235460127709291486359384301101340658027153641585130995221194880915520518617410454094168385560109002965966100628881642563886475119513185199656917121353387888115542015845011556136982408237492708363932105330660822827609938245601021086546641800406382747686285642991988434571089611205198361391554572059964482163295099723093156278744605173069415425596951211767986327220643470722058725134131345276099316012162927653335182478599681070051954159295879591403701875887649380737540337577470755805091584879767748616968034460443134747018107124931304238508157110988194487912876330212655666616951557861939377014899039112827829034668853037741231588543953078531007613777064648131236047418432487810173463718223470001387459738004969943855812389626544181492199972576956225550595506059614980443465908057819330198670854052252353800993557966261110964647378924574921014103854028869369458648029204017562585593535530662729858410020284294780978755039485334782799180808750491106609374692909035741778097635915058704750021041710257061713671305773412288118406473270777620587936599705907414942208045417563089529893255343058083461520732104028306394913595298438186962526187153951271141578146100659252003231894998333445164654694925978620892531977283945060202002730771274193472105406305736240898993744001976755858633310251021972385287703388134203469418324213941457306079687281912280870342654699219958638834415854511970912386686342689247550432276438898818507496080900712756865593303332854946668953348284388661868645029291980176617716411608620526816696465638095151124247736763255544609661572358552658853403646063692654909268489211636222857831620176630077015675231055721672457645506691349433253088112893792125802788776998349621714933884260244606324112550867075018546944646791259585825892083030431578084222601216982833796252324886031353831752348863953703614230519747780957629534902704166174592663770647646439230025615332946691514865703416299895376579738254638331507472119395068116082268874511853010604127983317788134910540724927364443472111712150150246667303920224776434129685625582062764545593646763497231616477904640490986414442444318009534939045518431541617588812386310417559083196064450397693311238578159983348524962778069525005459825230347074854006654633226848504615287192031605326932247697053995057154516711814871235800509086620202531804080052209229899680423034235030372842636484159058259866496419959578775930154408293111826021837201535874962233124699968219904941176022466055162636143948332044949876469843943702614688576029669999159623626260860451957087649961083603573090181718433180179081926681553968010948934987528615426410251139205988982382930724258954948987698432023243037228899663357080874554525945286821041977308577725352120351125612057721512706185240187897866747812273160111972612352264957918544490813678736951718611896852807977721808966220459281162994653668393239125319734214476596710132585307089059068617792976231894249006222959990186559921808073497586193181982599166824026779517410678264453308367840305735598906185428204504246085750650927100730309052852527384177168521361181533327740444330162192335709694630526578226174467205859545759762486671338837516553514293557434105105999950836431694540117732848494189604838069957714189244165004663440486457308610761612370530174733476968197969096174277529254016354777989374031624716496133221269048543520545191471866420710524045349557447248159769198478195413137930912104093813613894723370892114617098569894876203658861810139400976533906397511145514223928438782719023367467743245737265660815851593699013538485234751801873912329614439414698072740685694152625742791910362831679018333216531585998357324652330347482602517134933136371442108017835101128445532970136525865422564761606539414839092910793641)
            else
              (138824832653409324027519820325208400178564613129880667339614276095507410776053889401867515060772446168681547057299643120744632295793395919948780568136855236434697003577526686265577555132533662996050170627676914228423972328597273972591180663193393194544035818541907580659197590522822834219796338485407328545098923343921427592567413635161241010856438247658360930304, 273825892183556627451353294698554295921090350083458214620286504760614310294911882899840059576852145988882396960266933824198769486617486030685818782401286148401041722212367710258807845061898263716625272879784908870569650703084733563318402260005745874854324713934439834693545186902215128557207147864470441454376657335852342318529066251257188721548572862540245912198494067141829446988486454586379590237674072997637597945476586375156623393458265440500608795792383120990860530958952421697742537892697071769772432961028108489819595942233584746358136861300439903041274329058202953838969584705528701111618651178969571566815428048368638848657720955882700473168355710709426375887389617146294437649031533920814658520582685444451816881822141251603652657108383327346268044616578015016611637765789580430551516561685043074820844539188977063688188816017444684735241188614587385182820018890396876437209548042957403672739129475471078797552568615064079501960378296677298776880502823336942962296080873480425737631803036307435610133372040978654016604082934295245753097059388899615796229269027747961015392449439532293557818544024648050140224097160029378481178556556626218621519495092786254625466348629672812573787571685627355678082007183165783539226530789639188176988010168146168387224427631320601686521618241033914036936847941851286558566857886024196636139440112863068092229631677234355574001527020834339275535313286087796402205267786149508874050042619868392222803200006815789434612739074680897788308654136606374412317794008265989153454011331566755981204048429557325273542989260394868673026692055349096393309727805746394338056424213312236066989781453835955743650299067180146538263093975929046677297295349967791230428680803576615561589443078696659697932881840310620285705693386823179980862775355438165579923986975003254308175095561952279805317164396389058186155390362868059494821262800734681105655961301403569846641365808952290723800123770582677499719225108910368529882162570677823873988316563225621824412599740257337374327539048065653600007906810307399175885328918231595779212757840972854042357278550992245761632133698025648351172445819384715831920655608402546196427579093864705017754357024089562090448550257967123151923108140740767085028219498555300361571034245976512600475984715431093673415511370905281419487959947049663569924941917090707056516203225305233032258792304041013205965034815849018509921877739255207847254066076923217276076391971655027240614142591997940687855419545838835400005549084857407475014704420955259962003231086797027833688050257778201431320000846626401130801132600270173553885644936560461820833510464971357411884563943564065984269406741025964398822794096080612019954201568665793662462074844198425694669650691844497186056829308691240782202276323281997174855339131601012636637229082410955588759877334502113693882858909916978135753094010785306301076205685538347990113967611651490680941988591149851284191492654910332806053848389214835523277058103780273798228852772510694146213660583459924611480830266296123338265385428752974668399321792806239729821723882225047754179796625086743702387388015764982237802699341244035058426682995342719646688631004627336886955184121017916077095109589332044508410607404043237965251072522121998365173122365719358211975213803424404720998749515167699155278885161511380602043277908924851669397422705669474649119311108551185807855530682820177881653597522043551461166549287778981673059381768055495106467714887222463362751472478931436390955445119770369661666379379256564467317981871297631961954794822524564952704484381594758999442452040675487855979766028224250952438075654838443178659397435369890192721655603944083409341944645872666912831277264660280145355709569965228771304141567383659388068117118926321529666283266537603464957860966827945413643206124711492903826050987710322879846307503869149352285812743568257223645403986772224019606838663632160946333731837687029669101299936929440366787496455340600499935309582558621589663791573765932625868963468960244139155974994061982559672391776876799771634603955967394435107722780224444597010234948231697509016199606046359400119752749725127580967854947208040076882094385154920687303899042099518010675350538922524246080741859127658914865330284084605795293582565088910347397800000535326364766838290351584767553048155277540067290627878551950389572793492567246635616288250184573957704795727507891177470660513394117061411549572849609316536693621582260516837579370822740429348491817625014621268609546128482944614218456076966087837917758864091348963392379320779302736547719338298766551370453217800224537124031885259642804655198047)
      else
        if y<46 then
          if y<44 then
            if y<43 then
              (17250693946866306098798537285947606737131877351726105116555506266435830187390590328000966439319092834981465270383922177300354822121051255194864528260313760039233249460995271716389515738705945998637197316795098682061943454420416551261634645599951213964664875973362247028020296919170237224655527611889931626707717668391427471809116374468441024311328768, 6531926908007057849250166869675646425514698814994689546010773618858533489303913386738935420319298835514177728938437711830588951598168422197854407553188683914912092788787031969624793094202776416181902720810645306905364532887062563368279845490441103709516369598128188718490041802400869139829093001542766674241459364042587402346005344655000407049907662666066755250409975126891206222970183228376069193728834521301628037625066152739704529548265921414992381365780868355637226126990282681941970140300348776627939036041969848573971364855159795923686217275141853392025589575485469315645191831807845869775694546419193185688197960794074266529016014528311601991577763153330754606343694315533117410280582655270327229161363246056951880021140629725900632605157655125347708775889505633878601781155854585070313469444036898992201769188353328305269867271313347672917808342953225045764598734731146403527737231199201478455457763261727428051573742003700461550088265071583982472395392582419292474373327791749902430293144061000568720891202156608461264769147476975551774407049650262183192317292500559210837686214254148024453269750161487111749255299393108196916048691241970230820580401439929451666924447389100373408552582319946491758151471964461982623271483575560571550654247273656990871617761238977800568255701939384757940492916988985806856204380393264488269356001052014751245824574350147052595893544956411449740088385194185878511581507248829874478021830169750593648585515399514739668342275828927500743823985344354585153821266924201696201207759822906585209317726485551213673972358066884948292945874623745230505913870226363869635276708002784485642852013709148522701136668810766630094200904940282340865102164999083568666755977126108716819341325728394701329288600616294791330019132107394873481768995161452785630711627240342302246633323878408116125298976952167346349684776905149016255010793470168198614534606822241169180241220051251495699649233563259305781346926707368535198265020269246361689537204466035256865946453157508546271283804036591606936965539863939308914234909378287184500730771940733266672124042566324012094736988146130518113528166284155930140124533082559087195385110917466289575784265742656539936310591715244849884240388999519009951850868813251278774627986103903635060659704636763876445134132590983544159759616693051983456393874087650810351100766509224443590771325289269397460844045841952790929517875206765469456891128457955149173734496034228533201022349268507908409345300998504029346363637470854974732674384893276493731392835367176383241239560414996432694570312958165112711087658868393291441336443115295163217836322252554106935330692958540129646525714121666274180175990489254788382222468837087840902527101675245165115416831429640758328778515852996565601495145314695011481141025397226305857828588465663945441573183198056486899027592840693590547327982155856997446764801013405493208667363532274756081501293805153824994731621496451651070557165991701136545752263393818976341427709930831634312466384467697022955193154406831546302228965447632365418940970581904837527227256595041729206654627120904047219422863447771400865531118774191983649167758190491521370879047696737918081475116913886455616732094246103557671605912405715880159008927322348207000330751264470500258245056087313234563965003770639134421326199476907937725439815684808933000803547576051539660092605675205097973187412306264550510013354231592773120033235668960016246822480664689134493411986931084150961648296573336478832379228210113920371814051768668148611870960419763703044148801741593275712201935056084212337450957172577055983449051515833777777812425850731834891086527867347533147510177089389355584063885205708541522529799590729994767793086487085467228723972124777637748444794360256634949389409043718186936031418213620959626711070878418186390099869998320938156332652463462120327750405641925377847553743472211224045941148919547635660983827185957172655586729539542258060094329296815886517789075791450160120560374619047322844591587784283183924320145967652905722371814875546693984897916371062381277679438728804361846988421033191349961030241959346090905299985119671808886363076731419822294349114035984133369611023461017440911580782888887814038072742299832826505499334718928774280893455581654085699839941520981785342762174718493122976501772287027090829491613982533378295470387921042042137784985959841233167043849051183285961010105373150541388737949105827280645096365484580749833380081660555715956789750889775964476199554261626382132986)
            else
              (1849904974286310661405352634745218768336349337231819023749091619111708139565419629386809300963159709438889579951859787306252700407689733177247992724078524718179323374601833638934614725860484058670465474690205838773825992106904564346211523091293185516274196693951471812410127365752866327715629157496087268511499195256928711462822875496448, 161502174493596767811237909677658408564658675757827678128862044129557261979189857580161062002605682980633038976403499215713531322375320347876574166140353550218290706643534639516113494335671561568010854760399511507339641591787326078261124041000054772265543645097491930562213968921126831892831140604528661260909476393423774146666880037235128558724589057310423667355499966179827374416881706324618049925753350620203976582281731978150440425421997001838100370483368936012287857146032488314771134850913899742972605594329555105253566304493124971818562697233817817416573453709081772297679390719144441303104271585416342252243910985630613173611435568531501758060786099569647748341238470945892929582524023273511397178040341151905031675640213754912396647858916601524254878308675738202993463694194313077905785580843917092821492343058550665418080388605247055900151360279286431788751535530627181997262137675023881060552175993244412368466420259606237279652627391131812853130718568746205345124314617810907375205369252089243747743144150451669759815179224242128793673831966197617302493338387945936979882583971344280478691807167240057654751877556344137755176975912465757913341608898199764867636421662932046328243730641478182460922869461209937399506858131269807376689102239368790870702970593296633609687884560883101932595855525106834551419521821155956736499077532434362215425906219058664522595822864161072859418644885609250919822677943955227361647936931549638775303536805090086620360506262366476729701041587889255740042892456639335087953883421154654765850732100878264756604593586684418226608174459211081972333870154387574129539482977623116462982420527346827268466248104807221158753047369395327553730075410587397337890883746163928668959460051891955320549335879389046637684729819071957289808119280089294284416420104024462925221073359947276677445921037048897321297498995078934576438954539873864778132461263594198499389062892268662081625288398173176525130160869653594412344295620529541174517014570713889464342160693410779555519527563989188729920818460805161147513978712818913850184082445028773427480396218427085715885149550811016736042426047767692800593836886713294134195304721682396904389594665051579482505468766766760631693872474086961474956890791706224343189864794517461630983378332310944691482057044571448036931327111096984871600423306466210302011655910290608203110216383211738140483917773882834240193258385495969130496498046797078672955045821912536273643628272822902525945063141658303483078504156198341494724004271647314567142714262990898074095925796861250894802869557892612001790601544966033571220383312606899799515454829116863233349727988817215329957608169064861668340311767440341380371376578857252595939889482822499511086374602277536394257690022305160247486642308441151792279656656470822790145199101362804090778959066794221615554932076253562953970440781257084873682039129346769884782326953458389042010511499597786893515464830033738681259154762628365460829483278682632055719057844110744749514089052870883364074853395779344204832262713553774589243195581389129858698741551815665137245809597189105452802808012069301646785657852580792655672537896156494722582953280384807243616999599671419426602181522093639291877449983695902660905220578263750586126231330557442028493485556340413975209368372832101207428724390623532251727230139683063781145783680981781362322114058163098532648917678247524749420865079361638152417367765040625188872110340401597707653582570096455754523250060783574197128261870562040138307978205965128095282312867720217808940733740865935526351071490704514830271844274681172778215194429489106666989533003671500825002370972462930790566457995283841766843686181428229894432099982989927138093493462509949151106242121124827422074221597413036121652638695893667528990441831782831131704368692722827421296228205331373419856772991948510126284582453367131567856376601888476733142942946358018958811069079921370150167667746704889745682153685181974822042359340534942429787979274266496676337941322941614975609963321803385185682665621653428439255591039903400926994351984300231025165289311294555480645994301007748005637751074217008833865931)
          else
            if y<45 then
              (222960011548699750380484214753977969456515271942282796262625622202063551510700770233684735650348261769865932058122791011044828434656586579295101664862656696718336217281352621374699930822296150633216659186375840410543977428911581879149506175438515931689411281130147119019687102195073492542456682617625682565205766646561374208, 870098745134540252435043602805599291522457212839550877017636985900518250732395373309853535090801208270561070055792382582515089582572309266513528096787573698635939850490810798474040951336811957039332574150418328934603866569795717238441394237918566817214219082612928640819680556772941701518434531096096985220040808667010682760503095075848755084737197783758500102075282423275447270578588312884316277960645940128868381788503722208766318010094565548168558029155778455297570266020953566116815973278828104861583099851499630807345272105285481694599781778958614679448477570402961358665810252602766037329072868297451448170746762794040991305473189145461062449166596374989343751557856609014424213936229517684773352479855378273729440771072490479563767210059496351519728563000261304224956738003672676870325623408975959809773831915674979112108810644087118091655004782718384250985312233524186456425865543486954649657251859379200030745529152955835419459312448967489347695129841545884616300230680805185691168628700570097644273632434341309434684319260612391998762969335410185769501204986239492390036686794778027545477286991333307690179833403817188239640124274529435395939060414135696817276822821890331791327370305564028391848142986180394409836230521333956765353936735572997258471121687634765998208948402926895070486821425730037203214987576759145775740833612030619451411030444996881460654060953236265290121535633193584814534802738194246187607802100032424419302539958333036638608886700016933063327220709181120353815158363762939888520961101007286822126747905754102450106678368816117787956739081495115456426319585690265098544633017315741322280942154851806939265907181313183010745686411582958720295805940751156554774394276868734131202779873650131101510862563081379119199976487807533975166612151248635568229875040389351673492278319758966213311044123729356983983484797966193049333936012836769945900371902178883971110657533854630742343762912888246960210418666112777606416859954721048883585964538525109907951955003991367768537233713713663801961831603115635086060492836623116227791760194416247911242630432562753381527769569848775468030481325403747091485720390904008077577606200221387325871110640520965742920824316542174418065084048732158103782451864851177014848303366399927330453146406352165801846969934290609211404081849131376405610164438234308145842609377127377150898749171086598794673038431988358174617295950927145783416232892744035023197387017375208609200884306883450861372742870272331853315577769678855689142697560167339777367447289517213934643072340516817153056161778698605151664076814757891525817912554583266937871112765186254314194993881041160045374501452250739839080845728956889420001961406839199983490255290329226241990981874820111910292701605822263575009019634711207687504496910901170875261347680870691481087605262371709123970557508377470385784406101469624461151001763903933219536929758312060746916943128429386011072360699596206737641545198150292460404646698790592418356833766626869074574519138145993892665721729798661358804568763735370716051000908719974176985097750211540662609257694895721725754758046195970114024130782498613744213078503826182502446167165108062297734441396207740210018842870953996908883568389367690996206856165383951294336269243825855367344532916741152510708045331902792181822590143204276745643423081685361925790307317864668014723443448826855293129511247042886730487169190453172721905134970798473523270530627592616350305333997039827979975739470273607016093103633440819696412933015134953315876093013501867971463223946681439612391409031307682677576327326141219363484850124475878607397159990413560039941652192036465128135385068168950695423533846065879550885795523445680878781978131122192707386857753911049191563850293503605491717153141894443579924627524878609117393972863433514094447318211964212090546251882484048307877418835661920242914068979594822069007385179759510388627708629935384518650357660671225845121915483266743992193387271421674890538767963249740383779)
            else
              (23898229241620248613914424432691346687176994175971182768024585635796914241469087229043110764679509134919272884557636967359474236751578910723248925849401791623921462418008718511117302602119127241445714447282955148790455229570355494163047636496422593140559584867876002337477867869128993698954955041401577996419072, 21512385828914550555860150841476641276333202241486791682832745166960784070021438170908594948223114570387071013726088309670210231351694913093315808565455046684557941329235788456404982139289555180314885376437021146101930878775252689309720170819956251667897439399232121029961690339252785888955381302318357858465119302898450363653518537264932504113069138863776323003963856862287199585753181274345722770003282047544134020141965730104503400885501097557201633574671908444952646298728096955927402553053474964677627139278620369833957779865175525700211508577032076549869596171343278382566161480292246831059597189808811626936630238030878462232897761506259705352866268598052388209267820253617085779571832554348549063299799907228369752122085401183237076336402750941349260677830649912773046194376225330021998240199601268809551580553146854525434268795889633343386003750272278481170016046740221086250210402106725136270532203302153684939355353011161395894902530322641532911336476684469617991672106130986496557338198306039380220530838531532587655725182331623654621398109611571214965006805248293789972494665890022134417079899569480414384405897301633961395936288720672972997830529847064754780828569653503729348756261539206915001633792128314436110970669430470933296969084824124167071737592666983929259534847436023995358928734966042149892995483468203387939026868300839252657852955983421273012329621141443805284137391656366607467444428938807908537775779369453793673985019531752298494794725457980059907216826987590426627558802172289843815013987093922952890096613847965678388589738543654910688141375251214675497584789374664553283017795031675069080427003225046543724994744446839738944836156899580849813994706011370577337328557898667237570138997199386546639232068674328232259313763621351465723966382765133449017279977529435901332986222852294272538676780257088989461733122256526265125971534588599576757552048361727624480586255413040366745417234880506192357833809296518281316671698330496845465666366639370101058641005254605136165501412153743174563248015964334545261311183385478082683846258136265072283197297313600688867274949787254079808568658231040586425584033084597493676793434338114917397078851340382231843005089895925170473091229849019900974226081993160634181164394525816123083127660872340452798877068978634001604264114766353835961429578581174882595110365139222102757610101022094109840573157796230140115292676353477122177871874848481168437629762415524456514899559884048430544329003962199222471218396280483317842551032715146245731546867801227577151873582058326883529142663349219994088932815413474490084232069390370443228814284962238384359467900257401752727051726869537512201841832484737730850791682488919243814379572894337743080862231644802759291120299377578894751053606375691121802539444044545723104035463200386202885385553379875407409506127524559808774896598226690292750770689627508936241702099496685137387986148810935225794173808939837152717552594315768001410858065130061900520566654662695024774330404735615479485103923145841114907410032149472517518737566844289468513516253158347435234776184255888228516320553887887643876503224727747432722525271555707977249054318393954126369089294856499107706980725892546736175688246784210684589497833113546563520558070546388524850342321524425784396111394781343961691519038330241822725636214333494974441410212483856726199841783394109532915940353238131839511206881526746357728628831047255746564440194075433991923955793997697737816511120007196330365807796468854721841511639307853762901518591828195065196790287911169743844929066951931316915999857055396565441981335760818471651935682877738811007017708343336044732440950969790001758524733)
        else
          if y<48 then
            if y<47 then
              (2798663572473243305471095389668856634042382146687072277424220098483586241300176038906339503921862949836794082124984142990948519910681670334529122721242825491896847076096919605729811244941816756815120459075349102013197865220664169808151019089869945111417304178647079694725757781543640687135601065984, 4152030764130359006845754203708221727472820605158314198444228876389781791428800111633827255835154825540511722194273312211433355888177602976001321292423994841689201379686417736487415735097412438803257401469887226880082107901402368888242243156078311984672196573794833619218805766254007317725263124583423960079535594312385586361456513328239650230830773003070414217682557022670776025956739623508122761373542607603663972274413629536117032266638304051068494870080901250923383349771865879190988205965832042076568067347729606990387424152815681716702706420678069637842770099994927937224175956295253608701455933955199133408609793393971657302520725110531142451816227815911953583971815339179839233956093420685894794568796291940281219461924157412295422174335344479106923207060959663293942808924004034393275101532585766575172997443754786711475190958373507863707162869825276015909627794231428727965782471196421592191428819692174104770594607806754264301108015077780702476459046860710425518346921365169474864715032698386882938669567144362574075912492846211657813097329893063626655495704069787492922960934710540243883213431543323956159968345362015656055005471891966450431578929298239224452676943496865440816415003149207657839953099595783862219605954803177727701545782573182069989793730099433691801324616436912607681892999941129896600691638187299145222627608795730600599225402940829274147367073840856957255027239032091177185419424281894889092519370031580710805345769840140224469254484350637211550125044611025099398153044924787219455649621332567310017339735153598689606927029979389268728549660139355071307286011463933267501777943004016958701124661533517080892257900574832941977730898206411310676057012449514152328936660940726354053390868474152724708264468585089085737824465928372475446884577695778473523236532172611477421632417376174948473297487762571713135841456124049497755752783307350407988220996764122714097112480100383636974910262162775644379130451427413543908942901120086597874787623981993464218061203962523459106136014358262772626379048074416264353924756904526180132088684256122867049108032377773107145244995870849202742530737838940770212571265223927135026887783098758481167411244812174339048611167304629725546220880956888311521202678152197218812865447737967347243723068962069929352638107586581585384263472454183078894689491061061416401849522395645503047239190627019978851993092061037168807008110514257907118329402499305389714728957242397116972766837020067843474366288192345477763356220906693895710396464623585149114111235113344555690240311059723121055148740875602493980367404413725251367025554320367742270100599589886191114934504394177651826370114374893030069210875309482721693615143511256498151634438717074924668006862668113277087418077666849214271067744799977844035102759119722329096280654562418598599865683417389747471319055626111193545390617163236712377243374842766257633050136129223997133941654162294486236514936849762074859813544160831987829592985250900552502043131042297182083307320893834843357503329034115593434111175460096580619493330361519834711102611806394709197495430042328911601570725902966958900307457157379610886877250235966645049458972044703767447610039584495647970632454425532215057143680262116064193198640274280756483371013165959281043118802769126434294012668278075234335072113128862763804623930865834129179466177923910197607336786366933332481418398767465089221167009138772466534755732999926746449008332051149276305872920521215240727563118902945144283421734884934151463294436572580)
            else
              (280995815216331966250613864044027423356234955511002369283182586688824325150907017613762544475463328976614756389092444973463748196695971652767519199636658867375249841194926372832665959144155317980877514563987690004271989765631722186562309774871003261151843963607356211217393374188011520, 10082336634837726191060500335373964103350451134920425365318626603622604940481040570579812541094230133202140563326041999243535188388505249048860936551069426956320637124342743397782200060607339972103594915052219469268424846952308206715440934197963107882052525972968201063411549216953319575553263293364463161198376586508272826883606095598879166133567991667221158780584613867096345321899183417922182155256507300953159212540278558875585984179139313515920217308775461222978095071025457227913225630506741599641755145305037526995307838841509067721545656697414339549605522201483101823650935426915915676619592230552005121913464154280415489419417410084961525774404888653680115371106759866415811378378683721700357653342918604217692696256975245843460662766679364888700983969374160426377604269632712358494006097192122429436829282719404712085769405904256714348913969940682598295646535089752037422090435168645409901738479832520807294266691697396146394896441818162135114602203441755746791262531669024791454541363891501891173355576828706834267379158349794129004218658819774272411852767415848640445195163837596722161700076900477851642381423134292513437285972438236113473238621525679981706433070701467276870763134600184895303810610910073439083704248533341938207808287130595980340315839099012923696631171607365787160003610309553615573716721786316779687126857072881224118737180617678603378034101570255410866457975572256516407786395959855990393212435914730071991599758396908627310927683525281374871860436244063452170847470887629582645778893292451860255030379177865422555207169793810126430452018168497328583268965967826745196525886750524860335019770793566414266697942453578857409480634470546388350708447028714869395255022969882561087385002183639602845075842895743877726234768555461751151211746140846553816999430094284788053208779963581968866028755345546766374109536542131220845709616465352916766689814606001311540159110590037533610647039392666362635788326071421855324183031956926542882652358180324396287052564314080258169555171837194308939691918263066073588835959443711101806404354623779982374848669116594641769129831402890426954392280408876843202624836017026393282614755178873164312928650360055188477335636151686854885299352211109408506826467091261020140841774589620655727618870682854201666431245484650068100536114991605066252965711024805465412307168324670291999798649104642676373841703733903572870501940885083322888177125432714675349206407866616709947190342855800340193513549908564254995625254259398061679463064630089717983665604007853984111527867472620649072187264559463644373282108091881518256641140977390779673420156192766688332862151256347410409843375644806743364505373778827820123596255716888385675125566235104167676038997321428738519154787052082142048713411953507226161557476394276847603119286287211503394543946843362817319703095634049994937137845138594727675445773409044149429983084058768272700067258355858853961941731028927798903034668755790438732220728730829342495299917333058364752787492488792150297959109766085044920541859847921887110690672867249741062467848854447707181426926951318453041380966582700188255722735724838802456430169243105117295847709153015355907636096329727770515657021585610410159975844478638212265029889)
          else
            if y<49 then
              (29815840327989979496453133257093774841451118063390702682300441161287239214977609166744791808393651806103991680600687850392483502551562609547575234246831328146982193171034640244355673433153627555654399797466762264301520731195081586619879645928865683161549045003795072548864, 6570474036291326567573989659033017196161750892770748824505537087983969610443012174436598052379907136687514860002321396376450944938742279672882872475014705696260975789650323725817883455708894022731548937367554545088344460227710574191954884087344741461642279860829203537812174965630842544220660012384860840527161460097137788889160621054298680239205794184632920133584310093146841608985028329301302744194120184180467300696046380660735201783895973298163349076528909679705950702179983409830375029530723606634232750843669843502354104569815014073720428196997898364189961684019584312272900342170428543246890618428738544283087364942163313886109326795369225810615590192389263718833884062419576763249652630793076855183001534603741420115570542894996709102170863882747087421981119327299660464765749895582233676119941140924613883629019547954682789924072419450505547602347332181802442661552205906546057294558177344221491111623982501334954890637768847643454929566561540517610066566786815987707517406289909442544530065564316379841786930804289226193877439139245600045919404577994229814325986714859441252782281710667774338838634669563430389013477596132436119576753868918372085521269223847131833130875441805459298265716075070080399341446513775579193678479559341286053747172457792660015855680675775437553281837171121305768906153944713117048192607372569394875103325843892704567045130321976489420487514842883828848172161204457145592457620873466489845587006010743086043767599613672896855022202217437944367957477435887918627340005703555339859115020251787045075875005162331919113463538537744304269524774123267672201395553183625185912766867822367227171280064999893568580140385527429955339695239184661047668643366233499914174883377520831216899828471269190516948510225476488841865941093691863472079298316718742796594683262517611111701858455629688753058458399732191597580013942400978910340706494741327402426392488635818498376766215222203648722839225438951644357118612152668234800710618078572347662927670228542047858911701255793767760680730441911285948351048611812843772245094488670452949891905382679005928476879757209425344015656027290637946840081028479325710677761757342614012164088016984428607745498385676105470304653829089776682945150853791196535960485974838936890387983166037243159219784834737686481747595304849835208313832710866226425190375997402733874279066978158605337918175105234995970951825832853837032883656066403989519393794895369427216727786680699685629531656888969167077173195115567180605433146884725081363029377928126641060749213263849307027341896456938103529106893731118949396474498403325342421364993830109575554633252207579156505510642797958799430472548985146818912520761659579238858141283681898583257996011031352883484402309728302843864475714271437339119806568457334602384301668528344335231192940756614269458643439460980988974215740510266763602513418722961914319322779973936281911665886027584135464125048574747587880141806171701890177490282458857840002859037479649776564331873248402066320670117826653068091964997204752824106788586471451502977836902879329677960572264045394193344459)
            else
              if y<50 then
                (3269548903607036929736117556988077152715083520925701423458484303039886756037792650252683344632679004946195494636075406419457011897945443894794601915298151019815397311351846170180473536279417310416402988765274581380640257357665792187608426318678503358888542208, 4067441438598284314413802773518926558537004776568921544379960935503774152422179390141820141482331243813275337604292325563215370291940522105300273013136108902334869926934989585626968090665634283252826838714541365612727657880530520529907738947056570636879268847364848239127624368552522243293542088474963322429764219238900993061223153528794225902041396213785532771316227228837700855454555904552072906124874262868154281225598465736673820895465105929831083485043309633867570875977664349534384846506804742929902152178758587387758993424396866435852407739820800197158686309174093234857652508509309369286366725537241605037662970660384814690224794266016581812674738370943831891731991652657565872306747125042737941233170865836389618412838712447425601964148312336777812764381710629191829508685009278584282513351203201560361678958148640686941018719905147659547818427732938190327984228950776668494477263949145576185320099754822316467907248787347340142289582597141239956429351417690840436425537922924392665104147184306591127672434560226713327331230263769705222163269999280516953486407330806574384548116252373489598588795118780542454189709015082464525650519906878673576510427529331135062018303124159617470355193906879924695823365461040528417390596763915670998280822647100009971212901035373769392665248578447410708926405231298303880841395608627653657022173272192207353628357878390752678741422972689216764542952759382463960687936547709154778232510261635323021689429059558461274736683310164940290343947758954651318818970688127412798698299508375267810342646878073153954636372467758451661345944362053533513101362859168111241738791895369477103017393849029222146022683723473896491399678082691489772931755788114159067456852090845129466835468093723492952406697406928053591115887989090831973470864701506780403168802829537776565056405895201370520751056190373848660611386253076905034120993056852570351616753193111262815699004813483487056354132119815316249987321726447448065056544469617309516578446536501543580087422429690175803936025580761661904044444120775236438456000264016954428114270939355025657581753065784506979264423041423810066281322419041602514477428934446145937065410763097674880541222337677108770176543164387757275784290532315137151553263389994763909292572555645744303988054557429007150159813980711711422446825255536416502165370358330479371414800791385454738720398989231817455506672860291330182249874929900142864934078268794924297183781615400235381767420729022755213051918378578773924129284417905110978501191161252897334369245184351231730879507724917860721377647506376980972616053044632113580076560362283733670295330442836145175893604735101873326314816865743889809263528543062336816350751886241634840434023884158713598270979299507190786167494117257857804337057425273085027470629204123398175254154330578206)
              else
                (412459579792232933570102610629979029515464325887828899921423558451685801405587588108723726592356048357938263183589398336500915340679880981526923014274231711733526890928424108022460607769384196042940697227354091498207582310157171568873982552834048, 32403038601557351153632011637448822219860601115787684990650374206278485622584854938492823076224158513255667585635937290114279719211468911430983629322029039213217902193482915524927813051565290743076442798981497157465236266869414615046204633580636276200660214463325883527183706386773543758342625647156834073051616547619062308251076499256766162320399829489263124377849951303740721187937193724687174098045654537977809802692148847224187403345318144649521235037648445735156320740419722567483243318280947821371326753108896734772384206935767060482922130099783504895611940189536694433055400360029616490435267843338383037360046900398525383462767944527625413900854757914888419690722343476277073401113569634371640792250595691027929585103990238665795757659230216584703031632269910310167914768689532589094077266606706385484102968185082559563034599919038012556549980354050991998599752728728843201595213534170472440028721007354176691798919483844841235275853874990739890697060149082147927498779032491054525584346366967205036172969835864013873102493249563413939096445549217427500937882211858578518648897223295149744271584430067561882829737797361163401555396756568540047578372346689237147851451527574119945289041761629774018367669765253700989613564228558494670596435220893751382519363144948321300007024094516521303904685616448458140115937591743119273719281458703309482914547396603664210691150071564844520659137482974641417404549428559628459056307499540358927686348343363879416633305707055297820069200063988763467580071800101390733609114819739260159848443845878891295448501620589267342522706744602140030327594536689163316278781943206704408425998020240695476692829256473924471062750203390069189822906009948776855930168436474643954590067930044703385674446123740423735011296236192484548676782090938830208144148296934669377368419371581673193340428044398979899414870520302810858974753652594502427371967991119300309240652682507188507116577144622298144602121778345721503082607646507959819269199762422691489878136617443979646086188078330465683754955140709063117301161338245699853697289356099951485182637389592831981608020596943061789748447520196801499659257053629051823893865366504622235181409373918752584675855718380665162638520870357906586657144752977997133489328641519141311994784223373101098439142321962780897306791595806132429010501336110563251174242512972632226783178810612855858488312152583444175462494129671459572593547236922787527206676524451806770676326409452867961068794172730931687774119755890448127708770948642170981179983932465953289790201590568503195814171436181071802414748802934319324172203758833070347806324293063397670446027866044891001241836876816868)
    else
      if y<60 then
        if y<55 then
          if y<53 then
            if y<52 then
              (36023604580726357275520081715238290595865117100073423648515023922028653175025830154747503963632408817826308002751424085680351431261953712424768355235838492958782661450902015029870868496765943221307335258988305748892757208195688562688, 6327328325806817503939117607760196669859346051953775351272741705973463872419952334734480545860166906814814817262469709520447922300960049786767240762792812802946340278746446628744258509506992280494530311187195067131171172879945623706631712938077487832965526158172738212484718538792837760105020405056882408746452030007479135472293700642471341347263266458557133438231979720729181389412421629475775014826311234082534497105902363126909491564395159200603510450704192994868321315997517583896293319179084521634740400021360649977338466248457142535417589410501617462653630212468936984879891127545131650122591222612309549701082738352877380609304983346732059378468189148479442833474626018247805201032850590745536194614416871499900911871887762251435508842939464213908938926791729592637111592704748990334389226274801505022147265059693750944090336576951677789876953160054601311995522353016210924487679595537083024836034643815106442115382974029848663646335916700916230155146016305165102226953400116930006623956131954466455380045687837682440736256070469106610294854255152615724381197129218043272789972533363523437811951785712112913819499475186078517933372884014238002632478712536434980906931067552017215234222110562290512921495338987787162380903160106863185111638034746073249966951072654713327165460426987162720521416627165755547922628865803740613339902178283521591475498124995703541686802146076188061946286542699692900063761204509165049093835869080139478657277902946696849166113668956163672443520136526987446323229075301092479437407610967255671769281195999015516499715968231690756530042633796910946142669933401434470037172779003338959316480732219816251464851531063691206970047721301620219858901002840380729615391025340899277415436215599309200264456343338431967277192866138040252600061746935411024841297521044767910236709984105998091290088375890481851098365899956497999365060391025669596805211651231335491990846461570396612572050519402775759396995067256864305033439006393931170451558262045896103131767638857555026151826937109375833844006860206738417429408170018075433837521340265949788120979137023012304457552393162764004731921140606000992941234363545739181546659687490825716768930328845757078394430283526240096997020554869590448356774131953299692784867675384738326112647211155640348473174496479135054662866983607303447775888282232032874187156505872870708699342205707637473859191927605431)
            else
              (5151657264289543527739579833321390733321324781858613231013900141188423498228823263958756991526254620907910365128860498214091790187587723861536737195603368305726480617945907992125994138503160786625563185310502285812957184, 2460139816657163802524325617027202364110565152492278639524472120973589671922104122481407011994307516220533521101435800267243179043574554557231493708706693975192245362140124580772932405216773263196941857659818924418059287391163429097445236177089024967314746933453798510772388241319788707968749851503121008405276037275647069428905487605666268393468230272676386707858877764386483057495043604697415358843370448293650388020910766590988067065777473697561373010084292235286890212457826368131186153672776100900114386360942042002364922303167002686447175990825663141071615981097194782717952723289493284255240310449739184741590595752460559395406635171856304135731727578968681432494623352366604908051404277669380444879848583137843076215692316687140500306709102527048322932059707586872001526437551676827601067833591727259109427449522891903739897300073023052541967473125411755219009011498343283735854635036605670572470330180970718169319633661773738176491017761305938685259491808823395510919481630076118574741752766430052193390024095669881283990249866266110351766479033681011374415967377445827140252019109757614389301533080206234434304417237095210643391969401397942621330228822258938683257697927775399427981230936372419707761636491406662731478875078061606411785923542818068993789508105151791972783757823779467478902077258417531842001140233699104913750563186755958524371146253173276756028531784940196605831624384602514558759721187805511743403554186742936857622473168748627047929591804840582566042424133938753310891852031258050775124801855961126747398403841876361079584152319439512733207895891976792705546634541054923830382890967383855192887066506993527154443837232602281143023138151667111694898981647526875383718110939222318724970483403673109082003204988087840253251731232434408087631483897125388925837887023213169842670855143170792627357906767514951595871624880071194081180558906339463678062635620190628650184215242281560749715562091002512081196926511859889531242730443396063450219905613431864257257278781771116862541692253432833961199647038417894426386245905840987084712532077908076746973799163046341660222152000028476989520523454309510388175866120731037959738329203229225466428719430696133842718557901258212982887622165006360787678191958172291889931953188385639)
          else
            if y<54 then
              (585675661557374970689394263222130277271048793307105063073717905434869776303684922138078020888100496969982690905306383759284339676069315766826401418113762285213657987038304286251036303697552072320622159331328, 1433276221451254899977813054206331537140997103006752675724756808882075224524607538936604490756969755262598751166257591078626335934010287005521214612461989815220778721984711564428865911877891294902858886953048851349195139452280512988773208168038743096215741673266328940981449254807866937569511480030084542365258840995556932329381395923137612386155770313448884173660230954128683755900335662425547845281020604530969056505911818605023054220209765706671396079758338062640302399804609753358182803361103399848133474431059596323955066895581549006627375714103601616988881724509412360422807576188589551429926944858616804912919001614987830643841126053262090922645499108080637901720144759933488644637892094277725181366242373569858389187272859717416927727028318780760900596712174835950312773918796860345650593996793334211611166849201519928284643505166212565431181481499738159155201802129482010184738223795339030164410483681897139498081443821239170092243788397205078009620994198407898002685066823544072615972735764205835761624756081224094318908182815978574944891815438943429989143036756195068969086205383026961188441833070130341318925440937133951751500684442225573479784599177063651131645370960734400327301862222961855708104324685360911644183017784366879939047948437593676418619476424011692771124238556793040983135743455517678141724716366482725413050009667239429770989089076057449116184592386220517480552415593020044100806808102768656626502666620306149335993947517097286965384068627327987725411888271509622626741552141137382044617904973188312292900135860734714030597731398513847231503987899842528951727218161691072752999073060022413075885682183724960193268324553143497972380946111393721626664568265718171702441833399029631461355921162507562380989763145422510074582935225876384616280421684787078151830190374008530582249656020064512464708232932661821687638767835858189169099051668472183489629190521544498908267507507617180299460690728191312197443952378228304590703810414202231974961448196521030877970145577333643583946143)
            else
              (66547978522002738110988396495834141582337075587250081022432882834387392119462216589550705383116454632263825042360279666019059646418349033463583910469031990516374575276617446441068722113359249408, 14056500165897930110840268127113338622475809643475309890103780857570269393779111844195266433608016199949647891865518556704465912192205946609425007261205558835916634009685863294201427199320413316750344798291502371699394924412555958402375788512929263413238755120762982466062128458907781413752744886293815712759430321995883634540235503329137021694944372153769286915031109633688260271295400765646815739889693568731169156869085205078949814246377039405447238220337118200093500690049059271290489542583700775181744735110285256651076196318357947112243509944591650653195519470850265711234233126306205292669135375907553367477793979960311629194131459089184904117950461989614399724716857471478485231805158736092385577597535041482764725740152998313445483307829675996556457290119171501418703053291152398218191063375366457742381915947157538291417203100656927392713184315879549101466762253991431528129611123293473902352552655210602182773833353375233533349583461590223700255575930685812815655385832724223758748758231836448261933011027224800901208730051484157887032507219359404515765526211237998418964482533042201446546956652769807392686111707471962761876506692884277852737597341424728729588049379638322956710921830883494546479838112368803390138053776288246115815803788954968627197789005050249348656560826776010651103256952888305596190977657177295785327733947620785681699265284740850170934529445340272426906328868659570741268349508953191002477142058814380860783907666775254947020214231524293409097529099699217660736182880570258446803538752474278855720534981531188717779482541599956645573808432789564613424797256724146868168639046946031103358512357289924139852401842715345660754169522866559289374228914621154385347156278201007095746119882632327235367594203130177306443599438479924708915075305403933676274221491081412448692515736136382916712664781663081518043957521882425171009053952530490626295615379767840584537618362511)
        else
          if y<57 then
            if y<56 then
              (7046940529341749145752126311422081490158904874396997238283920486069764469933016171237911604731387742582747989871966432243696974652193381696709703016092233890564373132667617441873920, 27843211394163152669471485393249129967665347920411050543706740312061672095846775650973183528029291702174152992186701404902964438811436962392098030514568698975166596005850885024987759686839698081940534189792779638027959986677115944931719806561931853710352118965083039132241878644526988280912638722532350256229140726578422812721103426577399475257622272456111267380154790859883246171902779450517747095421696954286777951233084065340171273354209968563851696090827774673783757115870978714931482425245414825445672878241861124258271826011862204964937588327818165411825157579840591510513977825304985699184672978178912266790089180167132683449503922063527677040435397341411772562735317479293439283884736029896068767498202480114091820253732164990457088554188524252160929326855541159067539446466021250890016618349379518844893278770648076416293477456901984254842220373832508271146730606120626736222820803471913014300539270645412362248928209980050649526527435177868561239903716576786653237755167250391667706271178130130789408050069403513941079829789623811438436361837916450950124144191756647183731689160500623842409375339931653701540941565072191508957315593425801245269642417047645894321135412048143387894960683350309646251532897171287003723576459838421933253729129397582909875907210351163315628521563051861010721081754919335225410033037830480520805924834514413840455737397798999967840111507871777884287000802272912679653086290496026560445388249668944211261738185900413077557245148997747889764750333301500082639708597782065659648661370983694487489149012713234806950147940967759582473517463994607852475007387839536590799937933725717751891835803736183821287488699849523297463568325433)
            else
              (800683723671440168433300768510231084509057828990169067704386396374747054070877416242896394940512357088255398469595503956095278905374207631812626354217544920694107275264, 1501166232998061805223756619369430625068325226092091489436112566971820357656223872163418799348756628381739844200323821963990762559007608216185577230506608810903239594426928915186643865265103601884844668291843785607876494570328155954331287187454414590704394206464553149799745761765173864351827719442098259028044000556316125166673170538604174164475263341239673011688225543699263764215723821930821251553249636522547853714555779132420824163885257564406388106407593958820702727378556234931469343752089403140856934945953130989565092516137098726363466076881953578700099369407586805927136885529311547601297322418944133839416199095011558713932630142555189930417498027244895988466166825368043936568777543882547562706580311078470370173685390506488073131143553292436023247832803670638736619446211568701956636196010623071279931019171435240775551572462273844412520129431733075719255234471513984045279927137431529439822952429280069043762416768453027567579380988331305388513570272883138654287845716527771207475166393359985071560205564007605780258320096287713485757043996262386499285802447916101836377730230017935448861916700440918775634834429617007349090862495611788168698698395165120663834296091544770492423934282082815325262406717970070189750788349003064282615009323653671100821993539000977163314585253789602898574776926978048195378552770632629929359576369972016558218133708860649435164684180170723055652302098038371515950417408886291135523601167294350053210405454525165929056038693827458232843984118479751719003804642279931074109664721140728535931422136247273613489856444583301859800539)
          else
            if y<58 then
              (80918986329860884056476993075541041200183093590398344432915126557054862692446884729148307054188692653533320839102596432594667033883613304030017587285721088, 194167871689136171143429717580186207857276469199245837685232058898241432195178991108432315847042651094443454181198556252527231123887120353188789288013201511818268939292235078367277034618825495904872653721091060295116636235018998782134276919596995584722572951255589292836465500347386754923572979775484604384947619877882203604325408079271468050824202238012827206450757776157603813515764838315418360978808488424804806859837913086648806277689545512097798740752688263129397642621363645432736333860045833372007278016127611438601049707807522238606389545543394606132671775426915169530201541500569428070587133039545487511195797361649372315811726364124623392888617354181054743639226492706823064290032402051623556977677821528248472143547384014070851104731211440011783513323846807206514675047139719578267492361142622802967669402435124695108807538046006196984443041749453237348941866368267304411957126970739360636936355732595395936997143992098333410007314426192654151859056781545109975895808591305669079532428977865353062668009948888025524827792364805944345409058842271274404762564995804654409979453086060876060467598795490667841842953816300590447695596295628860272269990982777842209406054264163537726133073024468465447133637957600297184242476358750396172276998812067592479708596718659422390226423231323534889718413104428344808274687730087596000146895583767127663107141685759512270002993978671)
            else
              if y<59 then
                (9199425120093130404529406846108709696026921024542923363038789560965935682481397761042266327944491166292939823716454469918887054701383426113536, 73829491359810746842599640651047779893403396010886549034427316153739088807811036506104670387734197210658348023484847828245734119103583341671384810658134313072402431403672470515160504728365588581648487462662498990505931581161732322570778070483848748219745278408974016284072283100726367144732942418074927660794939644715533676016157891380163476765060755594670900793462669324336812380901048790858926824965437255098560710556090877351343716193462574381825846604131525831158874227296126014175508116893052968607392725783600344830074595763043471732431547583036939356466543553090395598895723229477629740001974402231510832286676811487000681049365355831768583285835771512293717461070550065895317395741021318803207348300535132471907057214601152627540110821834443054166005302393620451405902557238929461921733612530763395460312468966071040151611930082291039743880130683741569434837053103166349411637320898703980752377517658675705657975149154255767571088378261965219338593340856266688575733943569909974391898269776945359398007734758243650985004693767726085744109495307356454173958402416196734072052939893368123761344669779391860408437670277906040049267726927162123174444199697147153021050550861727925102230882965997939665645725268312693576480953246923966420674599618093508162003904)
              else
                (871884855991458043288038499937824483647145675303967119919251039074058745346767731822051651439960123146377456969672346806420373504, 276640883873323175044724360751177706227690748048704505023197473029712888925214968433602095593290318269136684381903052750922104101894104289434589185481826393025094567283456943240324773092363391211899425580922711764326074434330538027251815224943892524387750818250549110854010122290820505920931255705405475344929661149961633518976093003372946724736287343796316633028432947170046085174580383576598391285559564736124138158197237496152982418060323071522407077186083098626236060441636758701669183488018379084605095257705040177467180843826084503601307029661886805623470841782840279256128669634363192672810053316662512960299577422054409640273687768704353712372489366351039453928268539483761958384501279922725046520216122845502493104819145289769490372333983965591805759573670841941450972480724215555826021164529368245069213929044135896628582695193518202862312642344817901778497547948808090796035765487134889645216265469267028529905634002888092297136287786427581216288430599187720323159236658345811579300305536330073430484886138450820276412777839601367444036446418633450242093696)
      else
        if y<64 then
          if y<62 then
            if y<61 then
              (99044907960634892752433584725985057015364922488538163232736959669504469519428401423168643623847078364012024247484416, 132707330757389215208343230566436943999055000328414774754235033184474468312867259952953603970970181302681280533703863488111432438312740643379933848678203181834634368172243635805843962870041317802147490712796444864313797207856354011011557995781506845818923097155688234114979460300849848812171724717236069615479500951303288629765284793937953679393521366742747972321307840715990275232837604194228690498438775754054216841061563180816237189807355238676171062768030794469773621576122241013477839781120370628613919641448094577357674978971481096374782423113184643581879836118678820580222429865294847512945471077215650737433918534908894140065783707363750820420532518499660106205319413809560621902885885274436166497641810613336043640815893764467326891019759476662210585861735190077381032622376620070763154293189022762873987071627603374172551933246540370855866129965238690868215363958088123658023314217358325578619601716496279069486976445115553555956264897822343102334959222659580005397236252)
            else
              (9571544282996379300002979851109552842641157123887229520385457462406381227050195667808536626051361538048, 1969743395158245697005737711025324152829299107663134230050259150598067374920903748017007257859623320764030966735428057586243761138965179220797555098579063984174096526193802292962475298529552734326233590120343204231857713871797661912693950828317416946177751408892973393588279323732899380866930578722690592503701655166506867673441803607395332210950662855478625845870358776167301212163887557027397057566915671807738801262895227572866642429733623490222779201829285962352778887023925409832185563917587420998699667072957108089580924458639704189640091715979763871620734623267858368585878424347062159172579746683919212167295971465352310574626300649827973293297745282079858434829993453295824500551380083797876848868382871929131886755053028920898245265238666577690870586589436848414366907312639354907003224451272501775638399525696842205055602416)
          else
            if y<63 then
              (1087164683496393117937825765021610767228829452916905415786256495729366470361561678556168192, 263401381629613234582701544825954872655995690390043631296897862270174154302651170244173279262326881327181125957256711351650501363626897580721535733858706833756563988994202676325073062023098905136990676517435729855155372835057435539440777298348552343680493094975314944383679205136828589653671232366593393301748698871607860695540521934126998623642892090353997282025211199912033984455338906317625112667424814450397100517495926004701025125761425226409111040348466120628126859914026846670301213502211607246628295668975663003476897371498090466065390567213812289763337403020395104603392807074918745570697236162689242434124906902407945726141160360598049063245287746931826741408586581822081057610194556844357899785597454995735270274)
            else
              (116246258746347258022686269639051040405408385706615080534196879999711793119232, 337027014164502771752977248793028886564975701983303574295002231115064886467647534801274356325798705343769180109045025160810770969365153601483008121500839672292546772766917713043462141278495152344620345728250761073294086509497157960450104352404791425133396180181483432599950242158277768847898641931300890286750041335650318783498664382442895983512558375358390958477970523357630041752065672800155426310196342745096841154823488670413054548747268214351501206872642644950852856592041064492595725048231516489872219490000197047989479490093643869698330975377395550209302596447987330076601011027090062003587990062632)
        else
          if y<66 then
            if y<65 then
              (10734563488260562429849595292611942347251019195506150656576585728, 19978965089073075135039315468909063838718134451307870028120812250815186011079739781047011711295182393973538549210907310596767813137828360296991320968667771240531239745319865714750991722543432468029870424344336237076903408225983688800566845495910481078360998355232588053789847634893306715754376482776333488020805658459118321242097966175785199405504578884805223579702286228472037066135249327625041476035807600658430566789588516569213347057854548751285539559912933045051321466322039808434516998)
            else
              (1125381059799639607641037791096474759181367064788992, 1861205550845092889870274943243366020568530658877458472157912232830191465528229485271650022872696363698778922960719338475764700641300015869739089264246922976285226883052613125022042410151636814191477642726743935133871084358377349975587442933747045151299295807712715509590084104790503885790032469083999620068615287853543148046356940101440280217507414312035849221450702)
          else
            if y<67 then
              (74605862259243697652996922255887695872, 103560555697624603513759686171882025461605610972376922429048998374210773235740910599027516260653070724424174978591443452442030487691077138598495678415412589596661902409702955873743339192398078966190138745454726703499227165249927416063767522805293949768018586745985172874662)
            else
              if y<68 then
                (338961411648775389184, 393799832028221834491914659931413693264393244610801944091544986902937921892442343728457783290422334661565591314774668412790543051409109099909817988829914400220101645011662966)
              else
                (131072, 1)

def coeff : Vec3Z := packet43 34 price tax extra34 data

def passRow (y : ℕ) : Bool := lane (screen 34 extra34) 68 34 price tax coeff y
def checkAt (y : ℕ) := squareCheck (screen 34 extra34) 68 34 price tax coeff y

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
def row35_32 : segmentCheck (checkAt 35) 32 2 = true := by decide +kernel

theorem lane35 : passRow 35 = true :=
  lane_segment (@segment_join (checkAt 35) 0 32 2 (@segment_join (checkAt 35) 0 28 4 (@segment_join (checkAt 35) 0 24 4 (@segment_join (checkAt 35) 0 20 4 (@segment_join (checkAt 35) 0 16 4 (@segment_join (checkAt 35) 0 12 4 (@segment_join (checkAt 35) 0 8 4 (@segment_join (checkAt 35) 0 4 4 row35_0 row35_4) row35_8) row35_12) row35_16) row35_20) row35_24) row35_28) row35_32)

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
def row36_32 : segmentCheck (checkAt 36) 32 1 = true := by decide +kernel

theorem lane36 : passRow 36 = true :=
  lane_segment (@segment_join (checkAt 36) 0 32 1 (@segment_join (checkAt 36) 0 28 4 (@segment_join (checkAt 36) 0 24 4 (@segment_join (checkAt 36) 0 20 4 (@segment_join (checkAt 36) 0 16 4 (@segment_join (checkAt 36) 0 12 4 (@segment_join (checkAt 36) 0 8 4 (@segment_join (checkAt 36) 0 4 4 row36_0 row36_4) row36_8) row36_12) row36_16) row36_20) row36_24) row36_28) row36_32)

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

theorem lane37 : passRow 37 = true :=
  lane_segment (@segment_join (checkAt 37) 0 28 4 (@segment_join (checkAt 37) 0 24 4 (@segment_join (checkAt 37) 0 20 4 (@segment_join (checkAt 37) 0 16 4 (@segment_join (checkAt 37) 0 12 4 (@segment_join (checkAt 37) 0 8 4 (@segment_join (checkAt 37) 0 4 4 row37_0 row37_4) row37_8) row37_12) row37_16) row37_20) row37_24) row37_28)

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
def row38_28 : segmentCheck (checkAt 38) 28 3 = true := by decide +kernel

theorem lane38 : passRow 38 = true :=
  lane_segment (@segment_join (checkAt 38) 0 28 3 (@segment_join (checkAt 38) 0 24 4 (@segment_join (checkAt 38) 0 20 4 (@segment_join (checkAt 38) 0 16 4 (@segment_join (checkAt 38) 0 12 4 (@segment_join (checkAt 38) 0 8 4 (@segment_join (checkAt 38) 0 4 4 row38_0 row38_4) row38_8) row38_12) row38_16) row38_20) row38_24) row38_28)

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
def row39_28 : segmentCheck (checkAt 39) 28 2 = true := by decide +kernel

theorem lane39 : passRow 39 = true :=
  lane_segment (@segment_join (checkAt 39) 0 28 2 (@segment_join (checkAt 39) 0 24 4 (@segment_join (checkAt 39) 0 20 4 (@segment_join (checkAt 39) 0 16 4 (@segment_join (checkAt 39) 0 12 4 (@segment_join (checkAt 39) 0 8 4 (@segment_join (checkAt 39) 0 4 4 row39_0 row39_4) row39_8) row39_12) row39_16) row39_20) row39_24) row39_28)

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
def row40_28 : segmentCheck (checkAt 40) 28 1 = true := by decide +kernel

theorem lane40 : passRow 40 = true :=
  lane_segment (@segment_join (checkAt 40) 0 28 1 (@segment_join (checkAt 40) 0 24 4 (@segment_join (checkAt 40) 0 20 4 (@segment_join (checkAt 40) 0 16 4 (@segment_join (checkAt 40) 0 12 4 (@segment_join (checkAt 40) 0 8 4 (@segment_join (checkAt 40) 0 4 4 row40_0 row40_4) row40_8) row40_12) row40_16) row40_20) row40_24) row40_28)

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

theorem lane41 : passRow 41 = true :=
  lane_segment (@segment_join (checkAt 41) 0 24 4 (@segment_join (checkAt 41) 0 20 4 (@segment_join (checkAt 41) 0 16 4 (@segment_join (checkAt 41) 0 12 4 (@segment_join (checkAt 41) 0 8 4 (@segment_join (checkAt 41) 0 4 4 row41_0 row41_4) row41_8) row41_12) row41_16) row41_20) row41_24)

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
def row42_24 : segmentCheck (checkAt 42) 24 3 = true := by decide +kernel

theorem lane42 : passRow 42 = true :=
  lane_segment (@segment_join (checkAt 42) 0 24 3 (@segment_join (checkAt 42) 0 20 4 (@segment_join (checkAt 42) 0 16 4 (@segment_join (checkAt 42) 0 12 4 (@segment_join (checkAt 42) 0 8 4 (@segment_join (checkAt 42) 0 4 4 row42_0 row42_4) row42_8) row42_12) row42_16) row42_20) row42_24)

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
def row43_24 : segmentCheck (checkAt 43) 24 2 = true := by decide +kernel

theorem lane43 : passRow 43 = true :=
  lane_segment (@segment_join (checkAt 43) 0 24 2 (@segment_join (checkAt 43) 0 20 4 (@segment_join (checkAt 43) 0 16 4 (@segment_join (checkAt 43) 0 12 4 (@segment_join (checkAt 43) 0 8 4 (@segment_join (checkAt 43) 0 4 4 row43_0 row43_4) row43_8) row43_12) row43_16) row43_20) row43_24)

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
def row44_24 : segmentCheck (checkAt 44) 24 1 = true := by decide +kernel

theorem lane44 : passRow 44 = true :=
  lane_segment (@segment_join (checkAt 44) 0 24 1 (@segment_join (checkAt 44) 0 20 4 (@segment_join (checkAt 44) 0 16 4 (@segment_join (checkAt 44) 0 12 4 (@segment_join (checkAt 44) 0 8 4 (@segment_join (checkAt 44) 0 4 4 row44_0 row44_4) row44_8) row44_12) row44_16) row44_20) row44_24)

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

theorem lane45 : passRow 45 = true :=
  lane_segment (@segment_join (checkAt 45) 0 20 4 (@segment_join (checkAt 45) 0 16 4 (@segment_join (checkAt 45) 0 12 4 (@segment_join (checkAt 45) 0 8 4 (@segment_join (checkAt 45) 0 4 4 row45_0 row45_4) row45_8) row45_12) row45_16) row45_20)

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
def row46_20 : segmentCheck (checkAt 46) 20 3 = true := by decide +kernel

theorem lane46 : passRow 46 = true :=
  lane_segment (@segment_join (checkAt 46) 0 20 3 (@segment_join (checkAt 46) 0 16 4 (@segment_join (checkAt 46) 0 12 4 (@segment_join (checkAt 46) 0 8 4 (@segment_join (checkAt 46) 0 4 4 row46_0 row46_4) row46_8) row46_12) row46_16) row46_20)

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
def row47_20 : segmentCheck (checkAt 47) 20 2 = true := by decide +kernel

theorem lane47 : passRow 47 = true :=
  lane_segment (@segment_join (checkAt 47) 0 20 2 (@segment_join (checkAt 47) 0 16 4 (@segment_join (checkAt 47) 0 12 4 (@segment_join (checkAt 47) 0 8 4 (@segment_join (checkAt 47) 0 4 4 row47_0 row47_4) row47_8) row47_12) row47_16) row47_20)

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
def row48_20 : segmentCheck (checkAt 48) 20 1 = true := by decide +kernel

theorem lane48 : passRow 48 = true :=
  lane_segment (@segment_join (checkAt 48) 0 20 1 (@segment_join (checkAt 48) 0 16 4 (@segment_join (checkAt 48) 0 12 4 (@segment_join (checkAt 48) 0 8 4 (@segment_join (checkAt 48) 0 4 4 row48_0 row48_4) row48_8) row48_12) row48_16) row48_20)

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

theorem lane49 : passRow 49 = true :=
  lane_segment (@segment_join (checkAt 49) 0 16 4 (@segment_join (checkAt 49) 0 12 4 (@segment_join (checkAt 49) 0 8 4 (@segment_join (checkAt 49) 0 4 4 row49_0 row49_4) row49_8) row49_12) row49_16)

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
def row50_16 : segmentCheck (checkAt 50) 16 3 = true := by decide +kernel

theorem lane50 : passRow 50 = true :=
  lane_segment (@segment_join (checkAt 50) 0 16 3 (@segment_join (checkAt 50) 0 12 4 (@segment_join (checkAt 50) 0 8 4 (@segment_join (checkAt 50) 0 4 4 row50_0 row50_4) row50_8) row50_12) row50_16)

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
def row51_16 : segmentCheck (checkAt 51) 16 2 = true := by decide +kernel

theorem lane51 : passRow 51 = true :=
  lane_segment (@segment_join (checkAt 51) 0 16 2 (@segment_join (checkAt 51) 0 12 4 (@segment_join (checkAt 51) 0 8 4 (@segment_join (checkAt 51) 0 4 4 row51_0 row51_4) row51_8) row51_12) row51_16)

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
def row52_16 : segmentCheck (checkAt 52) 16 1 = true := by decide +kernel

theorem lane52 : passRow 52 = true :=
  lane_segment (@segment_join (checkAt 52) 0 16 1 (@segment_join (checkAt 52) 0 12 4 (@segment_join (checkAt 52) 0 8 4 (@segment_join (checkAt 52) 0 4 4 row52_0 row52_4) row52_8) row52_12) row52_16)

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

theorem lane53 : passRow 53 = true :=
  lane_segment (@segment_join (checkAt 53) 0 12 4 (@segment_join (checkAt 53) 0 8 4 (@segment_join (checkAt 53) 0 4 4 row53_0 row53_4) row53_8) row53_12)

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
def row54_12 : segmentCheck (checkAt 54) 12 3 = true := by decide +kernel

theorem lane54 : passRow 54 = true :=
  lane_segment (@segment_join (checkAt 54) 0 12 3 (@segment_join (checkAt 54) 0 8 4 (@segment_join (checkAt 54) 0 4 4 row54_0 row54_4) row54_8) row54_12)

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
def row55_12 : segmentCheck (checkAt 55) 12 2 = true := by decide +kernel

theorem lane55 : passRow 55 = true :=
  lane_segment (@segment_join (checkAt 55) 0 12 2 (@segment_join (checkAt 55) 0 8 4 (@segment_join (checkAt 55) 0 4 4 row55_0 row55_4) row55_8) row55_12)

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
def row56_12 : segmentCheck (checkAt 56) 12 1 = true := by decide +kernel

theorem lane56 : passRow 56 = true :=
  lane_segment (@segment_join (checkAt 56) 0 12 1 (@segment_join (checkAt 56) 0 8 4 (@segment_join (checkAt 56) 0 4 4 row56_0 row56_4) row56_8) row56_12)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row57_0 : segmentCheck (checkAt 57) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row57_4 : segmentCheck (checkAt 57) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row57_8 : segmentCheck (checkAt 57) 8 4 = true := by decide +kernel

theorem lane57 : passRow 57 = true :=
  lane_segment (@segment_join (checkAt 57) 0 8 4 (@segment_join (checkAt 57) 0 4 4 row57_0 row57_4) row57_8)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row58_0 : segmentCheck (checkAt 58) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row58_4 : segmentCheck (checkAt 58) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row58_8 : segmentCheck (checkAt 58) 8 3 = true := by decide +kernel

theorem lane58 : passRow 58 = true :=
  lane_segment (@segment_join (checkAt 58) 0 8 3 (@segment_join (checkAt 58) 0 4 4 row58_0 row58_4) row58_8)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row59_0 : segmentCheck (checkAt 59) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row59_4 : segmentCheck (checkAt 59) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row59_8 : segmentCheck (checkAt 59) 8 2 = true := by decide +kernel

theorem lane59 : passRow 59 = true :=
  lane_segment (@segment_join (checkAt 59) 0 8 2 (@segment_join (checkAt 59) 0 4 4 row59_0 row59_4) row59_8)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row60_0 : segmentCheck (checkAt 60) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row60_4 : segmentCheck (checkAt 60) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row60_8 : segmentCheck (checkAt 60) 8 1 = true := by decide +kernel

theorem lane60 : passRow 60 = true :=
  lane_segment (@segment_join (checkAt 60) 0 8 1 (@segment_join (checkAt 60) 0 4 4 row60_0 row60_4) row60_8)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row61_0 : segmentCheck (checkAt 61) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row61_4 : segmentCheck (checkAt 61) 4 4 = true := by decide +kernel

theorem lane61 : passRow 61 = true :=
  lane_segment (@segment_join (checkAt 61) 0 4 4 row61_0 row61_4)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row62_0 : segmentCheck (checkAt 62) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row62_4 : segmentCheck (checkAt 62) 4 3 = true := by decide +kernel

theorem lane62 : passRow 62 = true :=
  lane_segment (@segment_join (checkAt 62) 0 4 3 row62_0 row62_4)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row63_0 : segmentCheck (checkAt 63) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row63_4 : segmentCheck (checkAt 63) 4 2 = true := by decide +kernel

theorem lane63 : passRow 63 = true :=
  lane_segment (@segment_join (checkAt 63) 0 4 2 row63_0 row63_4)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row64_0 : segmentCheck (checkAt 64) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row64_4 : segmentCheck (checkAt 64) 4 1 = true := by decide +kernel

theorem lane64 : passRow 64 = true :=
  lane_segment (@segment_join (checkAt 64) 0 4 1 row64_0 row64_4)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row65_0 : segmentCheck (checkAt 65) 0 4 = true := by decide +kernel

theorem lane65 : passRow 65 = true :=
  lane_segment row65_0

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row66_0 : segmentCheck (checkAt 66) 0 3 = true := by decide +kernel

theorem lane66 : passRow 66 = true :=
  lane_segment row66_0

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row67_0 : segmentCheck (checkAt 67) 0 2 = true := by decide +kernel

theorem lane67 : passRow 67 = true :=
  lane_segment row67_0

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row68_0 : segmentCheck (checkAt 68) 0 1 = true := by decide +kernel

theorem lane68 : passRow 68 = true :=
  lane_segment row68_0

set_option maxHeartbeats 3000000 in
theorem all_lanes : ∀ y : Fin 69, passRow y.val=true := by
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

set_option maxHeartbeats 1500000 in
theorem numerical34 :
  let k : ℕ := 34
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
  have mass : 0 ≤ Mass3 68 F extra34 := by
    simp only [extra34, Mass3_add]
    exact (add_nonneg (testNorm_scalar norm34by1 norm34by1_valid F h0 sq)
      (testNorm_scalar norm34by5 norm34by5_valid F h0 sq))
  exact norm_dual (by decide : 68 ≤ 78) (by decide : 34 ≤ 68) F extra34 mass hz h0 h12 h23 rows
    price tax coeff (by decide +kernel) (by
      have hw := all_lanes
      unfold passRow at hw
      rw [screen_extra] at hw
      exact hw)

end Cut34

namespace Cut35

def norm35by1 : NormCode :=
  ⟨1,
   7,
   (digitsZ 2 15),
   (digitsZ 5 264),
   138224188351185304282022330889746260546380651530117505346452001048504388378669761116458220,
   1,
   474108966044565593687336594951829673674085634748303043338330363596370052138837280629451694600,
   1935138636916594259948312632456447647649329121421645074850328014679061437301376655630415080,
   (-9659627342697485487204264651761739856744735765462662378986578169830496400),
   (-39427050378357083621241896537803019823447901083521070934639094570736720),
   (digitsZ 291 58332767033355836191471539130847343069744532708127908295331873531226073843925074622133490744496278634515412801619595890026430000416364600585039953381125156465707863161834514),
   (digitsZ 177 3540081113965665436982743587362668123083103523140364137151072229141923710811349298794701563617627778044945111021036825689205260150730686776429333369164790303418801480894488039697918855337627566457438969216571239348886689150036648539117604242554905188080230786132756921128663650275135255954329190449879793192970199001421103394888157924130750199396204823136082222821076243801317898890021812593926462750570760957769710477986523397803546639778160034806305654054558417361136744468429774895118256215896459048570533812015721003300372830700602000985364542973557234744137705872800628638907255488506957220413602876216456116802881182778688157956895732546929352598719908530758635369887189504391462738140498477929103462200794146375849223449694318299950921119535130847300793170671786940916664634785922877113324654469883897654387768045983191799887146217465746538346546917007619495761642940021861601982722149916561137336810952445095339890746506974428146977500350273992126578989098770836844416246709406071569667861962230349478697031129059270536431042122905191063735780945458453883111998743146157114313785147982670570931825663711592527220282844956043070207890896947674856544987460386343526889278362622844992656947763807598752552991240337095323802186915291021775955639087430364232283389464764161249780292547335453568037933945174428421967275357958036474762738354019422717330286904123175117152859127449027971528867407337369317740197124269598381834934788630166438933222649319571153836178183817209084897984069047275817254672503301337407240006983874220622487597200702753936564213463799765218725183460763983359692972034475701715683460951015781864389362999064578926116454033333258861011307853678861876348119764070686109432661422687729556871400687488227142302832273581642129849290625526957534275220500382094013091627810501603643833592071116667944000031338796931571706564379123581202917457159611994158070052560120012249983016291513857576609962120)⟩

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 18000 in
theorem norm35by1_valid : testNorm 35 norm35by1 = true := by decide +kernel

def norm35by5 : NormCode :=
  ⟨5,
   1100596224000,
   (digitsZ 56 69995176011055583839840497241332099214699160772807946545050490340356342600923557219442561566054159008),
   (digitsZ 48 116171096777422402002409565121872913635971630838360731209378918118577957334130028249088),
   566738304965022911972216837890055827299945485933699932672638081,
   31,
   268022001283960353852138791302772953547922942425986490935224574154684831518172500721664000000,
   6327160709932261592080376278947021048946342560999067574294765966198521919963136000000,
   (-5460754462516708092920331484294192628044754389205672887948752715776000000),
   (-2403052626849878408659797416456696737952404300080298785767424000000),
   (digitsZ 270 23304339480821564934061594009147604330163783458559202350883195575810481150189444443375913111318577402949225217316214995670398845329437380907005925111722060452158874649065860192550457266072195454580474311530918551748972420585489971632554317548389564584387462477112391484531523483117653912345595017033468478477790051224566189228899431879675746957600171912390230967990812631126499935907109960022621065330194304464947538351561479547966216013388141331069588573775463963409811820118295227148800),
   (digitsZ 184 14663503390466102723458544693264384191730772901536114404761902920608231782692612265196734257514667148732116778421721908939713938028840876360472111396189037807972023521258741593698184309954411550921021414736283119284843627668436841901563054484700651960095390602333547246089333397090812300303503810262677208259975264186427536502611974386679603205018000957838929464103716663065070308360718687224141419176535404416082251518066705952106156776860742173623568151170681762517990471951936413680942038036715093064567988036563822303234861488631755425422384329978535679735831304940899616107030308328515448065020604024983487586512685079386368283382616863392450476512130984135013873689564154079216418481323115993498709448129840957146719265018255344030508597022586222065748067194364420298790000332834419350559673525625354929115322481342450886966964945162654611546996945355523290194624771897286828356404511692800406983164485980639832318131219558110027522929216749356313647764716311205970861883763380821965541038715165866502470121451721818191725120508428971350353748687035759517883403107694832114814653702334879544001153003458752684576139333851533470294350345728995529207624037978038117181974484064327587579873973847738604352751308851910663354180117247372804072302281903401034917089634304080822202697942576300050927593323969510856832215930386109175126500401277367497608305408612740869277975647322256829301522633314184769052216781484200095798260521731731330556322975114837438642356289192221936637582988598726405676772853385124732994030357797070310795102166514437522921822750172654695941697247158376296372364642049050702608052014015890532969840426288111362577518588321747598716756249038445699043301436476759016782479768218139211866115812698231721250731466536078210733885214105157058511846564117206975324120572052497997587859524106124623953162499664893077873918431967805157029295197948887084113010118913456201331618064244463073284653427905836244821466002658736241554343386395920389610151537724292996543100630335488)⟩

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 18000 in
theorem norm35by5_valid : testNorm 35 norm35by5 = true := by decide +kernel

def extra35 : Vec3Z :=
  correction 35 norm35by1 + correction 35 norm35by5

theorem screen_extra : screen 35 extra35 = extra35 := by
  unfold extra35
  exact (screen_add _ _ (screen_single 35 norm35by1 (by decide +kernel) (by decide +kernel))
    (screen_single 35 norm35by5 (by decide +kernel) (by decide +kernel)))

def price : ℕ := 28269553036454149273332760011886696253239742350009903329945699220681916416

def tax (y : ℕ) : ℕ :=
  if 35 ≤ y then (213312281340766069712297689632217021544796788787106927713258500460944274210361842504157257918176265815451101228352649640567562873940983091466818435146643536604796492904360066519527481586018163631152700631972620380218991160701977963220651472631380198264150528410549335895257629885554644209086540667102251242055637578719377491538907752176727882108488520124520305084635116914551836201107068291441845662121210995201924960222746285429527533304473129294181115172221704446846163785640980737563745638053358900519244387388451228219137425736025712090809018213574734962617829661757780863998214234793562271618900579749021557761010038245360782967147014985640063618592274364423945534743557579796497867937940119911832410878039226122169363899277889291796459634154172105906020324728787879583869203935787507505883934541003713017583085276241280953263804214831136833933042789024902683512153690242329765373273513390064262609243245349574464672175268384786613701822406683155427468139061529511628007476879314512031506504060962148829590691324286712721283132080706014616360314443406596100732599535874338959469401041628727758024069048061613670929071543580371835790464776334253481892995813645195042004757142391928756793267744637680901350377986413357796442813292944863565980651613436312681222840693300299755753929242483637302321776287743397076634732122758774652874846682122816717334122885514793508866768443299582808931759760494353652236841121392808442341637696048879773561268615900550664568682618977779842194942638816142571488687767054151464701935614575528271411520668953090161741615817831833611070830245379741858506683042953356706389496402521395846383230270457557646404100518043687513348449990477247343771816486982381334759948308561620761028656385437176769156028222530895280384846270109722375266108931901724033193520124285325136379082129412240337729950873442247005100293483759605476897221414377156156082424249578594563729440625415461466451725646016756132179456866361089858964841433045661192390000014219215243000545297424718995469295740835289739807910984578086615282720528305164088589882613386522597757190018161858299564986845179745727138131951179069241823553164700999854656750095690064883932345488406337795381709384044803048823380949862977156277910491137403360596739722440415464109440614792230672599502292621039092606313325364597892958492625998335661735271808936219324023301185430844853174566586080220520491967665884852250326452911223970414207553703136829452473489968534895939834087279538958771372339291214338821042078163863156553010674446364352269686785361197655682243375443079704385027840677246621663341494454597863108501587976753440868835209882480937303941480121660151887956036987443577118884388294800074224882047490018819247565735230037463317881931730458532553658713546473231983058553468532727215461763644662233575142860015266844076087666415941374655872282928729248736627047737845965920928693046653395572269955092467907928937080214785722722637897861474008319526336849028059941580034851576310062710601009817287357883677603531958873831627157507242533383164803302704922040567687896463579031214968717757229484174609644888957271239660750932002776134850681302050953159875038907037023847122240232572208546959091747562669074194626260090583402340516993640149299925475494614755264056882870959740226954892691077444175044539387687537990274418633061083219310811159279998038737941518879027895948728845393037550369941911637153402168564799088148075074231343721704036354967189497839616 >>> (328*(y-35))) % (1 <<< 328) else 0

def data (y : ℕ) : ℕ × ℕ :=
  if y<35 then
    if y<17 then
      if y<8 then
        if y<4 then
          if y<2 then
            if y<1 then
              (40239104, 229904557730043608754442807806269023065882735506030204926968385738931871333197106976909736880)
            else
              (12735190924611959652352, 3344587463439136384219845740548899274889729726442326955848958431146394752757280527149355787701542780202988143732301720935704940979380230440567686159496053064685571978991357072801394100497601813279869749873560840013327134654786744274655765120663503799017551762407620764646031871370036881442934899886220015969314990526221201215973551055419360749241891570723728833836435997530919831575411152629183523149292846014361453255271597650151323964404090327758571211651439251095980093146429071937789617724106817135992093318362680805603808883787993383620483888405142551438249546715337661825459788190594649339551734564799725301621496919594162384848194336353624574954118321983626529329644816584021839431212037878930149267392179330403614967868423866050953460991722380381640565237220689993957426201299430736536920194386803718534312617484863885260218782652897963055064584843153807587614617992381124737016160573347228999862380826804978456691357482791507442296211247842802713791818515688875686165162968748636772711719535331641900552690196842647341164852403335941600069223135511279426400873881476850839975203830884158274587940782686158086999576381703216720509291043766150065464270463517553566965554002455479858160421421364878249242079815389293165491535669691775719876647198654340543962658910724844536038802569971681463713267841259472858428417679860924430911202781048841619866971792320158523984762049688240128)
          else
            if y<3 then
              (101513793072158133318717285677793280, 65058920762552649903710609614387158460486727329783012868458778817430840806073096495799324301352045088493165006794785665135792969061203731384073711980688009334161239883814608841523461174887119722462746164378495915283644394399076640121277507550629003841521232142696348163651741264713358897371518162337784940813761245310303839126495786415235906770852595111772571250540421020715451628272394415819915049877867009208683381819912816500963541151363674085980326383271707560542853853277588624392168541430819076168289464231075695180485675019488260280087349749745911695184123879371364582071999542652468139010495504307004590036984216795925809799669891270660734118737698343742680697971197512118313787776109029121083287672126654721880315248366903744234129327237496409658429113216663106659536641239831531337761034974822438516817356300696718800905680728470870505456347901635014415528573261567720578771768572148468611068432122513074133993165426843977287065137352707284367365515607247051341199357705665386510355297096370372341008042865195602767089438132696514283411273292348074282725483179363177716874516248996305586988573212634973022359097964766400233893720398963342432280080541746465754146129689301867445753896334151014279971277266064189000276647242377455721440444207242327986072926712452937109236403835906771725180393441895339122271758505303120742329314625852303904791203366266059033954855093177904170570444121299406323248920042768253100118830549943185603434419276406196023217027013238626456515993464630333739778593490190248983880472685952769428629915211238628993949249160790431614867358347156469728510630918655256842371107654284218666188864555503531404760912613958225799353280263000241241145810260741535542441544557915329447116772522232258929544997504211032939262461797306547760038194658672397978480476558837475077028521640561739685641639860806309710340562680902705003264000121719074054678543686292574400551922276305839622837455425147844810717431595008)
            else
              (983467248133882086845063107655689042673105502208, 6794562474193279564875825206015288512891867419654824318249125737678520735545219672016292203753809053646324625671296156632522329655988947224921704294384406939113623424461820040280164985310095713855250667663025168426119436550834707660014503812479216286778294476199072559581849813449018792432408214501923697433461152945895015288899177127943033735017742910157215270158022777651329494048940266245119084415409575608008341215092304736824794367437559249073337871812766783246517590752807029350853981946659978472381541828253627919186182489465514058498298406347706821584185838291785651058000181146698265462049500979558710245896008171124269170209806573125374803630778160959132680404966062646140651339174576109256884793749628491973183593681447192805733582006437202971472759297912890109732592196245066147061211634721548981789657860441201814794481473923119550982215582342018501923671556239996273799446009993013210980964082622484275137996286297709413030859854816101867941049742405516126559990941237385969088163364570345374513194564875707926101979081704764778681410432627145196931445655877664745195105251652359857827473473980720307942357350428418890761868603812763944379730497514592149665054740155425451930861910861202069366991019960831479770522694494743369466707032360120992425975794590928913232036568740451599690452693602420496768659496117788639507170892778941028508871284121346354285093731952180981265842977046182387391644906048804077527536095599614253670864412161665704524023708423154775891967255641303969864395353368426184255492550652057560247305288747949165672955471675217162476974783842923030804976926235178114196329041935503560658712811248633931807562235518326819835272714599155941181503031024946902847068559967174103018702987895635828818699094475668602342156175425624575911599726325819123686899440119209662023555066534293036717679366400942461323116480315876842733241548900491335372527266137791486301964492527605792925766246324099493324312056453204382706004697148818842668799465883503860330298104495468221806409737849127258578315751239207217139833666725813743043622075519111679901148643720828842960750095678243299328660344442317137852765295273181283155317989690819719145840295314986167006196332689878166178833075923934501864317318729932400668499515490308291407592984559199126674184683431227746988044760556017046585172266837566140275845791155407963271316598258081473561829068203428385431471656251433901792398579769220757874650849250216774508365617234973960749378212328590966723395081229739978319295416018073421672249690617734400522675555890754597789474564981309167326066850607733949873716803857496327969570816)
        else
          if y<6 then
            if y<5 then
              (8244238848560036754809856438865045703037350973355760142909440, 7043652154987860658890405856134862252581431222476714737973663699995344289258602560542342060804100041697255988424875648148294484763259255214587008935559596278011186540582193778503767627284701014322300539104718570505951268392682359263693586121749417899109457625331383007780980402725327700981222646326212790386568393195968722256001657818270688735409888979114132803431741327038516354016805911255563197556540890447736469075388733973556143528691609170675120475120127870827914342514220057813537443282946932235131327831531329210479655587818250035125821637753405348868260571725072508785143622073063200313269951923982597506452702169266567954309985913720963887967988234645096405163679249446018127033477098311325822488072300301838985191709116640013873050547225595795365680214485994689430068207210708504807027217191490712063592714854532786085539670223869589965844138531436004715236968392450542888409949053025614153178256351952336708755441984288817340905916113870349703781733906041680297310306523791848062375063934104334723503283928703267698106963547423727340592087833386459204707773228522401327517358587179996992520638208591225611539852839690585885909217417345179106683009007113598006120054862658355869334291513017394303787970284041749657222254488918741533659032217786696993475532880425078071361745925260163833154470490579776511463007556325430220171547182451316915907372217326911335164852436598846557195096589327181576629076341902461299127726408102585901697353998181893007049700624929130480489437095342360080476881910081912013154512710802737968726357192244331161642111388114544648725647371176674767034340130298294061122766187792549264268985800742767626087404102891655982347641500087657710164045511591846119823157555443852317810401025541488439482019955750287915643552220864437136591427442703907194550020286572931331789062229557593146306925238038855393969304887294536687519199319539915679009006651734694192029285803791985512630532719115273614319412100691960057444860126883092103768739014001139672954152797100124755399825349226365865834507467830373421695718856226917643037826726100485955532373400161496345864887181883589424874865445317845109207645762536147954075360227625235915668550840630255517284241653708846552119108017205759722013965699445610508701059566657025666174033088061952016141906883467030816134721343677322536307874401286241549529173044384479712155884166272256469148431955111617807683671148897449406436565410440162167880457107159674814196926587447354363754357435891207624531339557646287460925011308768552053099965785249764463443748066946768145283283404571816829849299302872230042287017140782408709258828140569853219302202548577662807796878271146588873384578961496754977099334964976555942699529406309626937497509403397717425214290557646528715032509720424792366061404711203377594940988190429268827902774244625237273540030439347216701055331472962074496216603802017199738472770560676247479048687241074770891371803935424541002863459484919662008311686958890735454676447623529475387462826113901254124719933356121169154791658547484614575114648510803307050625724070783071935682269313005407378202632065725656975423051603344330003926750058986930923596519274867704463360)
            else
              (72427447985632827791850965976436291720984689205347857869794810007133356032, 6918630454189827847696291082551252066246016026101831879833844296145284450579131632506371201630342445282021559219141163363843100348876218215550171116202365268875686066403133621392690499358562498651821141931607253679571468258745853980879244616377130759323314757976815747361515883790102243483933590053636975487527135436479143201924718688425457256234963732254619243513844219943336550104180656364182563482555462834965883686821958757125314746856428197972544482453492050168507038226207331601718104468869481074714703318015840967094578760655283624391779762680418356588690149353667396484258528526183337364744927377846730850963738481695027241713644369898841329711121283191805751965019412751950837437955453856830229759748414224519702599722161137980612335396806768619915387990144590588861443088917342130300097235736247484020883359425430847517270485021060968995558306459496917310935747136256018148141042653192012192627796796616087398098179541021551204100633359140469480059872305819794613123437553532478677221908777268761580834796022750259073520535996273725733720023181747579474011329463861603395294860514567896152246217693848039126897359624376618052843867282586703407558668814288489585783883975810040187919984254033099026881535526955107870559908060243330307582293685477804920658678796060649069309978695666378114894981902452929024224850111648529399754385280083805143914006447859754262901569964656036065625721043175134054351831116454461491545186507226579257195615840787253253648703383037807266387202310573133363680140902483778895082846969200344536058504416330247079791068029087553515585683609534346426849567817738506969372600124235089222070490052712292624144219779493770832032432034290179844325286156403669942713449066366872410236019608758386486054388697739176847984127820385625424083514882756637957648061911555433830367124997121195289054252585789455236945196385906876884222978628629391207127765349057607898710406764432293512426770137595630735783199284952614049208782019044914419964956452748608342496750149020780709036805211377112849657853808628405291817976980001162746826693668167595980854938849185672011936585745944582962813019568073972423507390741274361379638861717006983636302468069288667416772281299880050846281962920499168498043045364273582005702937217236403730244558169870917322080561103875720371834591407989310088130297722620048637566616518037168046723208452412606207313275787748819963651594930122287017101215767126085605581924783903241574524090447754805072302251386659258858152452267943511171509084531727730468436195864788419718311223206735171877350351005947094258854606420095736419082058277627166961139463479359455076249863793210841330481217337745146235966691917932461865722894146040571337849406899475605562415816587267828870750660712463371698860029062988338510193191450547457960353529896904033293777394740710308524416022178654999533986333909562107181386771092779825842655864257613302676518010026227406818577055973063077029764918249240258212577821645525289913011232191609247279294070624967736153503948304931776497786459026672215240746984010142719496558541338859800301454878333219576788329934416797490629460441807228847567521561694472561112451588737367121345585156259760238064052941924670188535139869036117044739546425693251521149326645913544966006833055709040575170388271597703980043612947880947193465214583199507898031724706676903257001092884801683858091500104721126960668646415783194300860247443812208974210080343411808982375412950376108017183294438482314580543051433214647528203000104367136979423622975854294290239331144379065020515428620734802825840908338324312333224884759382915547136)
          else
            if y<7 then
              (605814396352216385176116471442700799795230937525493074707962177140688553563052430852096, 4509298826503093026750837835546005818323416618463957768095300795345639082496294612622987499801394845018998587547887038292999890882825772687297583442081138055496865239222023165498686081923068975771401216706917578254141922070519275470963581995739969056869013782382581842840957362946619566319593120441528275476233960613830637293208071266792739731905040013827001601936538097754917107788870909176461548693214285163249201182605832303346896508483264857926268860404710650460622562194835607406945428063133229791036004871803074047551950944263915541435327799607500692378004067266066536167228440009921393045982609951043151931886692647901063882248485423933559988679218300004654452054841397019072428145703943984929737382471080900609917279066270145911219395738146132733358802190012605317278974225564531862246424851441832544279306030430398579674670437837883199805885913745497676313814081289918462365720681048882046223558269351230816990561788988530618493107448134040687231226283771924491320321048963844373431268116278591518696568933734735121735958955337185709789615283366144287861807506299483170038113829005688937970197048375236553945563769160716172051285119612671389292461394255790050316470711364139361479011890570631053324110656331582126708177499034258718000502617329063376290188525230671751918837497934804126491246133416032252097997225570048986630108119755388772579645489671676404096696421105281922827636637727741042094598213108421204846371139419971811969995247625981333589963349418826134302320800763978077789918748640382833139168878272430230069027975648981253530553893132584912988765921952751813743517196413887473433640423469031174336243705476807751045521273342013318361286161783980589001177001374511224204753655837072836656506421120189916547712941478174070159617757702894208424861771346000525845780366249695622922109117648409029077876099539474734113891526585217525449103206342007181967635697496813521874075637382660995695319808337039726025095637934422367025759498617316024997950391735849141903093727980456452737533272308666551373267317337265659441552294907532480573898175299455051706035867756773342988476677051667694850163097095208834915757653860754761205456265181435171689265682127426444146607156471785525999822019886142468559873503615258866417047223209769466828642557618692077643001895053300520334633903448428549910365502661082547174068372000151881167224578288973105836263489781569277511321499591961873805871846811613321255712334438887562643940219187176597241492306646849536570645781933574129561774017746204060049599785869656443905710079971718214966368434796056276541809416227827783992506082681414387285736078123115962647533499366563266583605346986528664642040686405743129803220162677694196834345412204183724475610443219261315644989864174011282278245241706365944549640351168239009126876105334595762827068127899826058346111937220840589730689072345377243640707269631724752043677340947389973087629496828059980988482250880752877673899431050750724789815586519524145826984793399032407634159894686289910996401031136596110900690660462963770738415480578280126922546006669150944996574609199727137524584865767868524815034129436379800460650837355148160717836098135916173312396640268253112632865912911791402368657819538611663424635159157261527880433565084204088751208574787571003576789711476038750416697714774694615880218559196355778532970465844174829732608827087754329071494824852596353388425674140405150913225313342251416983247080054649175734105827405016206092083084012537688335188861278249663364272358953752592032920160723489342476120447240230380082733267389936943323693512351271144318528974393417234581073120591949965418927931131763487785407769277271216560009668220948583558781069092363339340013078954208885579673828508566297013949275563920851059946885599890824404902824218547530216128616376366035449081572200412412362151995827407520506713201660817079275730324196181309893093925219356026172778021464389201421981341446633938804110624728038451485024913791214133789843933498410478299334238535680)
            else
              (5323999769969223320328795243975831977131478461893651881434477672339437541168487060447580626591416320, 1173043531896612164796771973089504045254078984048591432104361277864808709137867372919395146212531103995606395216786128249383021236879386142424236840926308069377638056565300086946519479422356614044206406651405109911150550838374712522990078369294609471567140558807983022360272618027591710367040409336520377926730291265637564788723350343503119122206884020426921191118683695947538676846214739947635184094071068199324591870365089555894465943809992344405515102208363674879970932284750039582265226085899053319163573652173668261944451244344465801042443955087841292457964221187215528564015890938216023268199411564828663233240790221199447873895395341044225786188426136874083610643226907040230118127151458098622126865128478798404786123677028023369206385140818407460957576047586188133295784483641327968598899221811374947542774271076525509005574457915525835839984064628099384014679183960819696069859752556386056536180598132856465162568346064956997561974911637315575412950462402314270525195570427659595898847352360508241162938361262563799551433723427681536759333886680993438206692018448442342314937340703062432567356992834451828397817881965814942497871861257131487067139332004928419680050776216913539399424805820274852482703585401966143260481584650084326413616500254369923488487371828177453203823854582568345955878351776578650625876208290186582970222746565644977345699301456456963961674945055486966519855794772217126462487337605491086330575257141078913742934065929355394628882531835119037560941892898543529853864511337036707521398283580072664624477371750421834237098943814885493384915181722526366979539383109939948327652699756721179931200364591578530204054649135887791600891313575156661764217541036719530376766600432898805535439403368462783341929252566004522671944792719594225835395381618458868247375577754026897635036845118454568452742907580437887547728299081792459593523931537111940010152113660625639370803908455950722776582630162527185101048595149167509242707084759937094254610058307528073609655485375270685298351240346541792568607182490634036620466636745083955918264947744706932017487637069561077152313538082801828790563046686816593973248360252192519367802464624070762857641609788331451516998450008348705642980836902306853814684328287524757294089811160080238962175195318888332304871079892302866612931408685062260202873587436104966997964244535257459264932120854860894331555257152154587104592659844580649913852191114694467695991305883274104721366924307650904372879513201640833058383807376097551818254993811625046982397242960808422817326725500620445856492647013990360705404719712855346342362890817180776121189946713021016793636442819763254770073903690654027649177077742023193430093321440222280780574505243371938850096451738109702405836896043637705812186184353318424757033891894549570296948044652621969125862080606328395437446602165672561456642206198928439989975497839892595720744506462241882669670934717256838537692070348414118035711481869058669904766124534281342261811698394478350042218707668534586879089689684952213234927422190621144691152034033471790738973324484267187130321649095828991981442767221829236903619049754150738015874951417648042051349880231183292674087305630401087509411570364988827011384726906276643807982125588648128495069879365606225161202702690397334147254033473681180721881761133370947274996277957442080492198421458248625888795188134284588592049088172920320737133876564189987740242513021925077472033331942991785493083012488344664551624026567107212379561819020019663897804220094956724078614369480961649536458809769713776251825263489879865391101800047385008702499740116781580707160364519308851642119574944671724720093292342797813265932232656676764872868157712121039525949256682882790079384502586818913750795722578638759716098840373777018907677684738629876227108580810531761919654936355390021787999273623590820469228728910132057560629463541406366488921151219275205880580691858159536320487580214894889298354832269683764733757823233389015565445465930812839387584471040185338301588382873371494988827322244915992320381469434740554145428781897678109317875785553092416288350918537191486417729477082107040548606871164057375679038007055162170527549360116886803583020195688852300133762942468027356254529913782236146538351546059975559347580684639934878904655994509475299316115178809542177610021854901060879387696700825842966448648714584909182814046147402474496318403398417055415899295267552415973376)
      else
        if y<12 then
          if y<10 then
            if y<9 then
              (44411443627367706386489960228804281216048190072289974733487722158330886842785896341281626690216998545757378314240, 244751496067825539211693274887048384309621488494649081599802063669604387296891573324704795217648513097192594026099968751281428259695759533047097714500139205423194182114883488206357924075549320230169513768907394749504792686335277767896532666008062663229832452621232663876108883788020278470508926981277687554899107489379496392810555059328003752393399869885667094610820962716752573333792230226765227846986463484185927476066953574386713942827848814086117751430544936416940769985022700272925859361236494949791334953227628650199210671479279491169728316612685925573241345589030352662915345012355783475639588135929728268624843465770667818183730032078435120106263393110668609040956368607766357149652864928322373053803501679785133275567827304212216251252606778657133391269436863223402621426434541682356469525367224007985140733339287521139150547159474984916528462773165981273946223354107517431174536754102741943362006939906227495354808676283081346697042426310298743975283199246067886535475424909106337435625161331698790238170770943713158186753245872574726430686678792290152889436192208134797850844012622927597219188731935372428894294503887948895522585708982361649120939679407444021820891715370349747252674426574065116961803616257698135408492104981033587350558345533431047108629512939055394721808796060577518316132777877971381628330036038403534108922857772429092035869018556121265226658791952005259285348118516150620896125921507737168432037416962789723788261221248914252059068081392720317531885464677814411663456740959188836310667727381210308770375714618409496066594084237825179624273134169866754424425070868638459738328946333273874196611582795307005941201452834275517827576543717662295875852192355359474456738784027993800557083124405147991806421217643831248534384268502365500951076963354299932983226175653249192350435993351435020151168191375995113957145371815094930337142292855508044830379566960525906786175841722835997665284415768288559640234395862897587692956373298999936895014393706863922092863887619359967140954210088952382982256391310739467337913903384103224668065125053089900963380854466679841548536149501519155617638578406482753580240481974386328144924307142147154952147607233794454477531602548043671295454089726069597968091373404203213284770576013894515171419833423600471482830308690474259238869443862932460291754280121254845006380754214986752530457338639629666368110463094328082549789884047612413751438427911067316640768626150103845164144410226357501489736874576027604871067246925078311657995518636829142258685301600095697108516961761064366839769943271487697831658862092948231853601629656165863143077124972497196787319256967379661955256717760461184034359317800046544527804086853263527513834146588841947251443011552556166462535079241809411754746946139299958194876442040951628853972428529763272280075263124839962192559449665894292185980551807652746388455370887922208532076530550949252100684554171733049071716425958497470093254166421678502427810675615233287466780168060763105496845654494112069105702251303162239986261228387185489699074394541706876833979088225714148472569838575408635686762870698527296355397196845835654046087591344604859682823763272743954262586590413171366472666716701244657122819398826763009222516680213968808467359060478685492204744875158156372941688852286549822641025205000405871969226150135778303169333821255424534891311290282072110864976353770765963790954945192798685846546665804449498807079910446244210449105881872915901996174100684251519575161266626508567206722434765176461129285128830073488357092883506864145007466807045029906928597789591785797437535340454967791525020216348896231056847243020918032363782940830803544905961125026827351676637865827704596004079371106113574476211367950829214035136282224658572394192476460332685407358025198078970103827038619846765663258814604845281613365182928172446353219823947569199638923255692664065116463375980395945381127152349454828340414070775980011945539022829880106923464366298822153573801841078543146306019691366297643556980826464032372367296286880974259068521609962539027077643427502321516379903273375376920130515367577734768097475254362295681282882215453748077627737825420173992398980341487852406741652669337925741667874595586594773769439964143744155318617427892028571773103389457874824136502062142410423317764194480749526851565972691743118800669657969329543660147521544169913876810852557636464796517781645780359944181159239598511910095259826902713843430787459685434220350019506817037579467466366544609509422562635181269598435774845044187644973792376415429590039821050518236793420227825646836468393815785845747641239209889742230369943873042420030690134333424783311352822716481535504391745025992259264633480768671071875801155406390953095528582381254168866596589279189629719805952)
            else
              (390317125410502846962927517924283710433976468161768495961886931833713638410422658930115611496746474980371667907870088893169664, 688382378017406245771488301402374373413411246545028755201035200056176709671887373126954760731377689738656147434149988853203057275127861574408377542565169747066409667357112824776783305580863389218249831986611972891666978646703827872550225035384835630001167853667915378420858014468371286609507863842639138676116905768063066340283404553999778785586271665738745834511879520597307447120908448894299493108974884492182419616599628195455884406676191708295488042200060830254638485337332202202164972943086928128249427936037014606248022827684285999652239275283080011233027519711069979549606327665915482791812653081271348197517195125956041364780034627387920323092660158741157700857943850043565538201096098755968801565625559497567837328987144082549994992289109632706617938455993171021110526295618459225095364443430962279392125241288442073397923869898666873377115705022371014808618455388891571773632714503031142142229400552736863180646779485954804515685895544031871072448247507280136829858002811906526550077290194920819603770307331195123525671185123697938242055120023980520747160096991286763957815979509845100072447429692027360832056931692206834402792381705607620598557627292248466381812786750388123015839038217646779770786734728752762726576205675455356366681528766242851491743355987206850532733211909973262653417284525025437747990159097392617594142613582650403302110792243040276032220786633369494212727223563839526457763394701059016254758267918503008090585654214308215098893976296423539730254088045455364807046298323793677757729664756404763025932259641419586346397783003095040790702808129821032726808036099444979009847997649479230372858650601080309719284331885056571552105232800393469883117072828969344902899412005519672567803493674878819736041182239711612708128230166760715116312731175085553064566702898350724491999275248320276841962817652918817521198784417322938496708941348335471095911545098179454592778129552611676290580654007618258510117894662898130311613496191153991415578584333489419416755596893663511051535467591982996935095545094305222335983989014966466151080969223549699630829488094705222237233656063817574051891844732593668995600951060853391584562591280459863933152507299957650777112078958113245826154866366220943247292009610308123432388409752534240454818888556956952662715372375472768488608005951970228799933316943452719476254368194464673327873448042954485686015987464655637382524777367110522925136738799696940957210264680463564346205466862695754640996744959811699571172832876954798048696224273519985944937563576744301022268962837818966374166532482171439268458675086043924541138751133243859646236188059591197596744830749453934233180538073027342928588214235578542883888258148332305036597370966158896254568921562803436418806147629760795457447624544247546572140957953723192403505430251840415253142591379748852625327949678454090963297254842483081143286851570420416435032063434506408827021190311512704667675744796209617253610644517992473309597548563923638813311307329586156237781146482325533065241067251527132379556068778233074994538537986648094625481296869385047696709246467288837671206785085772340043049444010743070724258711559562038919394266021473316093853433843068226143484461271720698569874346328233025687885722603935540884778477750795721351167904467231474549741076917992178827940541869925920112541521507423798817452940977467370501802164977400926093459654392508188791038643947183572796687394919428130916784692454909602558810213554024374411324777004228244599308700178874985317349560850796028413821004742774568334518083339941568013995023521035859434878929848795318815687633175672275457260998381610941743584331800640458599286920619795375202237663844285339637755583152706303937903751627646482371068880911542920977416472327904968537035767301092159768616847900671087269903361466959844863991630007381152024858784645151859396517167438599398156121082646748108829532138645915874828385681284066169818145468163251661752204096443532993356595830962686621626234376019488432800355514374663388290200841665647408903715621635912367829594502725843441060382140044663282578371866934168722328865184168205914049679472562339952643029075481133743242023237906088207185221274525327889319734120845236822502275396954398808203383318737045871182968815439438431813650027192106267717431559838690050747939420003168175985305650471081535608640038340720271719148516608931058810283609394123150370951383336300712638089926998396285726934128872721377689992735123770534583133624024320314377630340317359249906489548521395419799369439114924278685209566825049729768123991708121398629789007186918414488389995707414152752916341251135590086212787553386874224035289432706597345682438226709758835624228839978072017566068405961413896253766023409720117911057893558662396903271506977282454070374916577161910775053156673798243837391159172862276948787692611670698359300246204511116248580435074176761656734985517610953340075886356667829888567989069084456871200798204868783746138612160658268802517384947783668470419986664978061751131387414858265249261360578708339908284974210899887619806815845850839890678809775094234196380876645740342072955351864442350350786070867131713043305969336680010002405226530117084400032665305088)
          else
            if y<11 then
              (3431814514090357593643330891760445262492819893609124024272875395078715553407455834620684762607059545889734626937025071666286776889099288576, 1415668346166307306815858994896590469426839332522340091551340146384509826496154945395265784317099191153720639358139250449513906789623397675778638876796340625039913116762861242563503904674277655991293724022986444257739600754863500304216046627749828896734146850892622862183205285630637837956386836391048915841557398160990331679421985632221332255996037359399476758191204427954746192043840912085107715885443916625076372920840318250149168421821293223602663623346753446205225701567930967674292846579728724364725912570991063404832491885341810484452950520933209792342269735689464046865988882784289919839546082007585379817508205348744264958896941808333543061253510656977536754323191007756924018024154368327493022386884810012691299772241732792796819664255404763401019330095272864861937237234931949211871659070294990945623492370629765815031529192100437484602226756207462936013452241249009093312607812806899782089487769066078940187619864502083071771459627870234344728622604179043991522878859009770914899908307240166816384447059519803657341758413697083054490752777970731349023046300652058911583909015654514522903048694794232633632620889525915921124108318195791815172092538799351221854612505385425191362770388205459907953110151257889946456603100236427751432647085854782871757584775805609565724317162337560953045866966416406210790156871303980707021779809816037452341427583633601292445469388814900066109614088982334747572516670561634137940104403574398142800328068627785591083662185316420207801377663401636763945280437609468229264622373703816708674367026107947296931179535569689118869970155476218241021584734404663711942361055500612002529893470566440772258317040085060985111690070612610024072677933458245544250295564789505677608934286474591978928828698768845373495199427115335883045386949854773017495409771644287341777627567362708703103116908740298524975404597697810361445439080546807079918410891169789126912945642647217867411095784802884118586944432856238858463042319558125408469213333916981575234787969783149684282171390529847128669276579249454638529744434484649922466106829512797578575323436692166347116444562365432881064680423674684114421258608131288542168572011583120690383153524408515374033656265819291996080073370580344961736487982072128228441642225611485666191426253503860124293431872611752251516441810363700045835194142176334286929506376341967619687350336341988182417881873227984138615625071729096859407506486537798782532371288209845760478388048146956543136262488386965711613681631973544797129548948151514335847170637648344089274219533846867862548400187342319344133168409756849320149197368409935844519052071152833004192840349572991079243075919734917749916201422078098548369600178573930755075552125645002044933284456368664613607456325213959953833043213205279928493137793329031808171333232323222198039670497126005444422549184881793972522044068692958800609606793045611814554363813353807358244943833484905641086998720841501750614512011571726539411872754560100150444765803881375183694245982497639236997700546467639598813791216839258843598589766305004484299350093127628227588084253053423908672128408462780075319477335665243560119750081152421625362372636714223466543160954239221935239056899881339219453170340541634287204737151120032776698825519995297182746142924655765773662317524273909595829371976994039389424993603073671177175867136071754289775901390709993192762321989386466934190718899758229442649466350827841779564350335734018354596385432937691985915221079011086443675571087982801601408078915199532389453512817373529319426345804710702880352307139601706252873006116265788851823238669620520457101072257760277034179600544605085649079685079550012558604836553290235101528271934510591889007371679297998832336556332556340169810390807470463330978454723478328232815985991530845136238685535635853473116480760340442264015314665720659833732893115691179319475571324470796988647981368318334249350351544126529548537424157880362324663111349039340963548052517897043535980191038701695523530765201050905438861526445788710394869795005652020872783533597572487123775304871185521086673613163925280447169451997918797845640292010770740655623768079292183279634691635305669156761607019346443936239646512313831445953919732864162717494591084942448553667879990860386756288985156756943249583639863258883233695033006800093783274007333718518216499786095336702736106042365197652043663648426909699325043524187027638455806528691540460525118595446711567373866880594039592998564905729178333511380010101697545478914431860475391981561341680241941287140772728416777351419265524428460039344398846602828168951372914489471505371246273979823023208334503636089597145066429497420486767795154728981966371726786243155275217467718753291769312045951657282466702773420495234489311739453926410100072442534743016209106917488821477394746603635296961375472071690294405275595711026379878991133013065623722027289590209784416905701738543073542775616264540646994962131750865431904321434568642966869760298757713682068122842098636577395854119010057012194945816869275924320620862607728107976376485899139034944956526692954141938372652167544381987972739851720586961693500340536520739748516748261524993820576507885043965240360815724087244000907850597333986983540432247063568392837351539407992592330198328366470016834933347092944543419966776943701612685338110534395058484916472034606891412424104799544746920486314270314583699450595391775269572096670805861886456039471272573722066866271158272)
            else
              (23544568843597895057989037465387419111266205521676203115611881488535122320471515335371437084530127047396144102800958963235905641863431081496675763115655168, 100877598777431300586251196917787050697583575659996343153377668170706456357576081161135278085396428883603933556240526553222162058581551212527108398474898080632063566112837726422757007859258032811909574867194797103647777470182592922714574305106338297539480894040198052921345726237564534914834345473460873984685175302374427140715684300337852001885065950787763996789859386514217338009605197837521993108664289232724212083824352784988888154964446543325675973479381333838740984300607004437513950053915455857944936972603173687433766535799654613466045550843265800225055807459821247769239299730032039314775434102784474205951064207200271696614640544690124925766381008263370254824774838803158197888391020765414147572033885176959885834044322683629018732234459695101089347776658466906271169221254294002627088600426947504498197751350632824339961318676157780330005995329256923829470720198059705715517897168846472421487789378004562752669429689351966886007561823258251520130334912419257454755304755228500524056159112246688856860460765301827684455272959139709828084247824200033621497499883224639622111065455475746933830596435501928046527485362651862681694097951267493377095653525128844814821808701743659090117078431746511876613141619116595997206410173104400120798412024150722427865253912529306494626203869692616549400357451331745480925499618874517019347634667749952829400868653873688072476118762238767437568707595211945859938503433884731246097520472269820966886948914777766567971331960627625650761034634399697526379856760259462845896709455905267437771855151553130696033602567432240607349142275960721459210714892055480657257953604371692606760656540667275140495141615231169622267761515555374893002329118799714035004684129101319772190102045565719824188650199921064652073952304437525570351822864225655943021445502271530373236420486720406346395057862885578396337534742391624573488443545252047289163959290825054330953165826931047659431275673521010997837054999143523659339671574558080481872192293164932564304406533749345164237620722348142829772936008821697514975070435423533030387701609066048295430584892133362901652294539798418095912453584068957308155514106015912396700934687259450557430466772807496598947248628220329784010561466104894483323215739715202631765120750763676032947007003360811115312594810577731190047967461938712231801368610041274699431757936390359515830554177364514990795866866330931202447576595077959657241634612808487132325516788149584924903372588952280170848129663731757843099458338250214460833626923837940544201819119486455537557785646492975367377612400557646927932486370667942220077355920552833381712794164494400312505012762770052984945148652661929623037407806156404516168074199968103480286050778987811081775853391538514794873822882775374278093269276164918277206909940588015575333061380201418642989591301884173335283976986115635415585549661805331650658284798928389139164463825740285264921184435556961495266048887406218893732484410083331041218371561942645794878671377119084806190700133754839376567598151016978220087713061993360497991643141283597302019649890122432314292371178107219818540802781681694194615611006099199727042587730802909551572289719361298582431566139618681907557054408358160969329537532335386502261313860448795857290478305773885643763364713295598131931384778353972939103450245513646539824799732012874612559609560915589770771803871194167238247423540305967293269105963225892791954963069532029013812924310414232309668509106119759025767365258929922700318744809284037294364446807826416231980521827782497618446063131797934161233891062704392841112824667397287757044733168398540510374119148053286183928706714923848585228137803770488617151736730891502490177484626068051048449142598842459567752417392375412241379149503565796201034836798050643191128301420116567233706170573692312007089884436785814924110111500895306137542942933459217649185373347961845064286270741854329026999073580171252734202321924269250503055409067843223081789456593539878021741809884467162305317599796619490952021796576098242205593344583302036127243354739109186980773720267946928043109915037580100901651356913368162445633020968374689811172164621289079806818445327396676873953634884287345252527928874058442404869245405162805648662301926951007402065413518959951170981324290507263303145846271607421634587681959911276845053654400431953555438998861604351753032745045764581719966322004665765827854341417805797258647875319904127159388196363685408459328201045203492373308328674330514750898865888198684004953337824993893846158067997769299103747205896008322359778235621191783153050273493253539064282382936620220067906773576771302041201825925581742223128184146416976784552154645043544437331920573109530595970689613236257659402589331075592527542346149201898642553230487972431197613871211897548093786516584081497374348610708595449226662737330536732909269012607628065448831175541489433305876381835003444654926366078537074782661823318528124671864822701801172585313054772735511294990777979361539665128160487879211477117847801852310540010707195121304562696101460642414173451495027849129091654417323394882421984496790404918554157912475248907753273176959548053361370917143765920206647922616152355638185310161063209668020045359855606363766057988110639651037979198348802258124120141600661099735800894837088630296101450680398934270857728900249256001424781168272736315981932617762431399281205262212504293905987406632825142204752819695724078698928917556598571636440191612855626531371004035974837234096354201708301409561299163167802463675284085503440049669048470822979470736202591014540313319642957551206338870144644916800671539276299548064027847449687809720682364813853034409815159279350373155315019324812312181566072158157034728069136780979361497095324643748184832521195707275355308779127701928828110486520816898969249021979144059092992)
        else
          if y<14 then
            if y<13 then
              (148131886303223599486623695988594216729370150082319075075668284868254534747651772278448751085049498320930956633861307884409436493526684574362716465579411977323760451584, 139912008360245252690637442347033660896888155837657657815025988778929722936764800357613123130551036974238448887461086549853031220373244521882146018649769571961153155173897812100983811386613096174721135020431603729846880057040285610968536022261017615756971268419120512534797339380935687964501981394488070597390186002300342855055007882928159971614470862017103347836721280221355237783115627655592234730933099000889836162006887245838753506845995618206029037861394320590254191230836925742910765454495363615172005022028846408790241961845274620440705600082308643928809529589474232215517808970966550013431829186287912819032517371747275435723973640375711209654462145975057644143451131262457593472880509169537104152094651361971760450920669994314059435017197646230418594658302087819697944037055358402111199830677786732961695162334195031578512983473230801993080833107331189347737041102501696406624122234618662743793861307382316746535638735239792249336691162187867064366700708200607867141811608140446664217130710191016510662740351068862482432424590833319064797660943650268216946078238332973139165550509457778655147636951360835259129609105472419453790668479551154197183193529113873399178833903611400903780720054625452531321477609941563258756897037275497057492098254176792614716569791884403031710267622263512324444966871515119823612566964131788304489862301172728891010674785546245368847939331742890832754094355622201942326832449444517395397762363789672497039945102547211548326529179889022645480662889487793926572298259035198606645613316404804216090463320754747546703157405589335886754878764183293898785784658646756276136371197919726937492439922274859391189062185088362737953156723014065706427033833678057290225604238177826771621139760534564564982740237152599874150893404979222071559449653988334386922928506768183448266565776035262484476514706287558400751448086893092604056046794719069298268113026157937956243559761401086277447918476130384063499348468625977358222478324450752207049925500102021290083315846272089339568143822099493716968573645190642633059321389481855421254554962065419495587787308867503283691397201787577004294136887562397259447443794593822613212154500004411683966617965236285240998160257331546348020951668602506322873862406889771676627492425340957978725579639397088270840620754297130820160716731398924089386780813762031389496609202414720392412814550391903489871146216961038525965332753911359109144721210765452846845274409223598936382841008708438823071247501236156523367825067060141310463123449159460081520544734762982038891520079953820225575298650940047460257720843093359097111415400960120586574912097452448777194570331371449550058738544359760641504084970488733725632304314620486775784808535530482920648282191380353484390216133556255297228170304501006752190312031908649464138882604670961023521680606684248673849641814484904453831179546234536711480752046532719373038222886197714289649425901877318177834370400491906489308411929262878876833469017559344728914803532745076664534490007969752354335785069654981285383264556910549724025605763664308370196993232460690444679334071145070074999805930437196031860264634470607874310714372098198010933488985262338767641358103738211294766242010852726994834024407413347014140067910204241733795090427534466258773698117707496927987077100616560967314623924311684532026279112778544341573031341603017610218391727600529524908084738729096535488991780250147398043445085910885757791770440984021325948051692003557280137890007555585950658131652045591272309851251910711559916664625140610577208298957554771610928107858157821594350759664924720027861700792149194243556976585717941402155904368708097210260605676714807498399400262584281061209198750757822496162231034215974286308060672164783055973707490236072929912581565624646821352491950913661380533515086759813442925013628108232794381422142155203242728830082643747326502767595324974359742453316127800774962577584504079115313763324723415054874468726889952926662300108706897482926224563295572118495256969572776151664278920555302084757175340447856824797635229978943639884748453254500635500522368146731935829302599291332039675081442681385757190239127106497550887510833039988949954937994307171790667201086949986701339669634872350231079738314933237395040721658157402610098896439579536689652995752807284941967097400432962409420358790385890062155016840748834984149778311652560161133351795168588178641363571316330399326817903276952004836837807404288476731518600292040153424804062746242785152816068365415041334922264499783134648159381047276106887259034001153514459004071859366063293681981236280246110606187020246390792047636179127579319819751387077061607051135575171153483768009069521941536969815446556357729078513381470596185018633863049093018209726678854325227018064322063456485105912382549465256595685318242478906261924268597032917448789420290909006461221633764102070214646169215099923592598656947733351145168605562592936728358175253344003205324640898467444432488374858329844415589586730170485017525234382360307519638876068516054081422594617956284776470011154037347999313291925002000475128673812438488122061179371684429094396871816034771391165904322823090599119764219239669435784065438892474250867602242050350334901960270604981394210992712308448173609038853857782527571002826340290085479591658444251081701815855833113318537153766573275948300292262022669065038610194942951261682999064908771002230093725650046408216336275737419255124876034635657163715699523059666804035720433423936086028912122941769154433895871386794666084120719159650080866477657841340414553260206171083628797704421767612189174081844568727639800967931153516852280949935252523362685271767000425885944812277341828419824618890103374861736265452019115749984418159971050197136982758435861196266820606950971429083193231678535752906551678027752654300694062774419190571389322497848526978944278158629050605433961747725863869154533495622518869994283936298299316937882232222932394682428442186202377409356596793298833218613327892557678972205250719203739974794947894664472664706722149050513475978371337814016)
            else
              (1821544171905848388726089050464434365731906816269516610708847537167295871922879010049221615416461457156595994982840999847826873515965938078168954399406852117219679420948248621875200, 2748324448157401541827596807920844804168141291968629853340558493377400861069692607809925182298222312654904935470529856864660216660978909209020892959809982639423976005604988800481297547157591528787350833369818633767762668225701887234463171142593249589602710100446963598426772938950893927401931918819286699937464543462244499412705527938484394165950175401393725361590761417002180514230186895014381851351234618139911042739615583155619861474265176837997639912893584990148000917760954772533835707325393294383323937239048979241547506226990187848315642316189335985333251355635887917288804840333870965312359286245996743698593495254002332825217569135727522025259012465388043296857250438927414494166042969055169790959613318556000436626413874110949250324863924097341626929273983400175352035513634249493976088292565183654253295052801736974183358025762125203405464126185990253060166056701205604502819847769391572841552433977277408323435553771603857001111361158254595146299636655058986192746132914024265761474957137687977075444423080931938583352495075938121737840608988818050221659964230940767474468097767889467502439657895424262229316915986700114697011285515735726776226798781582759866468173374180273221211231653144744650957605700558607088302065857822665530527274406099048738894581913462189285544345542210916217698343608937627109244365981981261027660336817263217177893717952372134812869147710978716574460176285924179632610588062207738614624658176305041148176061819876942283759858513330902320883701978916157331554366510107494176395650278660033783373681829706434622682062138323375601731231253508730058920973651761828825487129008096999478896548872670769605517959706419019929318230529680017119310495471169421737886103288067570520939456909098662400228301614993345964670201795453610905881801528031684416100900572092108065272852781007769502431990380031247307338688785603512729517820421212534844928694981201245119719912942069370578846124466623196006638938980621420399903376795937239440552258592665668668437575829080606016187599157523891193971481428047151416861148110465897275734943615214640121344360360587790962771218830553643628595750316546164013642339210127412058754225918775084951945592699724984467121424270528942007633517978038702197072853647835726445407599808792481787990312160944502169902937994208846746856026087286504883514306446290979545833963868748503835407888092594579486352056114225804692449832833519193394261477010039678680717292489490240246364276885850151402465664512846478378374781035234997760339623090440099374058132352469577484869220465567086800487795205834631263212790332811099218500192079514727948625274484877783221542382279074097064948292472712912777445484530287698984929184979586060810048098062814677994718679647868272882564465208800351917945858617103497723142519775326986140197158225001127661912269156033615426683483477305488795087459043571357027119663028138437255204402823919339812949184356589017946028334114728221793655727215311581726515405131759657085023840865584016477492044434829343918965175731874999783074383856622745964152763559761840223975393941156822483102127976578499686643137164503134712559488464621112392874291472001276430047842725356907352369237351674920685372356023431489059353299609765120654357458494509641196131588038457299505002438077269219931463676372216896957218735940513413583899690839017137401316943904344197007902608791652624617882593860227587716975335481684921130135577201198340616549556146339085992238518540502533854473244905113959550056276408528125185679281121597427411384039447152358946778153074012514055392718961889834123398911371599886609691901724674613027052607571106287278302501960982212163542979079139666881879034961394673871646074563527316388301495455030738549184762567815261226153101029223692061278927131178153371033073641771174177856011708516154026628274304741514734092930044246469252130681037262306207406216766525124431168076988864446218408632245387102247625294793602278888405443327535588401415154534195182060972008860775343700986192364148056780344226354199589841639917702620642185063704308709549576193291394664957030493728128026699195701085828221301657230194055982118124752555990032192004677657498871316582337322160802766645835917451627329770697409770684456375743767061585511018313995946158578907174435370102598967797420529685939419004258588578852127969882158248684423365181816967887767043125880190944943733285372689432865511967745921649486638223638817322036508342553767260175266405940091007831852641667872790973961807733235538519594935775885353237435041890891691023993438399761534175395435584621270750513828924405255273155244347723564361634056866838228837365378205812606498928825090252038047666288577442160297938677116411770248770654080987560549465625848685369872220894577470871292680641356179775298113562108565148144520541166689475590784238041133153471176584092849232611039697081814983417765651713842074264248172833027748046944840897896186320132531112122683964165643344914669559787431602210138358943671887432794357670169376282495856810136770393816537214586221669315765798423055747533728698088223987801001501290366233941828144941168177238806659415609920188892518604315619313895806586837785830171753925100933822811116223367238704395274603009191640911864316881905572234926950922324279856137272919627030227349366225795904947075433125611793766885892055017841924771702398542303934311281766519201779497946984559297524244126934656402588086724255584202916817368327223469803346863028406437992281987084158873734326687360637614225552340723904477321151537408684325680473073297697296742811198880420176611042519534754805479255857523876085540339500113087637409539864449107534095004800830076567132441165964252857737836216086710030542104958040819639397697249596386523514746406250268615877253703716274288570229473839746121338481539667793722174771549192271491888834592531266541052904861354720306443866256503785451222076694715775561442814552035459490800697541376176168571106506628742076058359026247163034300923996217599417867737980205864236244798109312617727459650706589982637633516800049749971082933049755176608586332614589492968536701509769825594575317234961775139995393768621670534438582454893957923352719978554491301376382749493507093281620223494350030674634012801100885132090073402004643262087700423962612923407083156618412372155126717911059304867499205209980446632848398519739644086792323373464168720376449204224)
          else
            if y<15 then
              (16023579349148376203260383912610582405389630937887661143167593499624586209808137577844173044719523771623174972718695909427451137879074440995722910740033081640993402048891506033049136213963177984, 834276076258422022756319758251988398802094873954511939850571965315648846577694117079016905665363749062376060361700905075199000172771301723365787145068386460901834360324377799787254032407153570561197597245410287699573235515317895816207534670704522858383044317429899685661186272449790000975887742588768223928850911538046544858740574210415293167930265258731638603494053962522037648715465554277098920684896201193210237112800078728656893248940198064327579096320123727414419462086746694438819026054382250911388666336243849196909790816849635179622798978683555090659937421463462058858421217594371973211025900222275812895479199254922004577970999818473621871402258288386119739087900443250081157808807814857999167926841815967420996431786241874080596054750611647123326480039094134442227282478447875639715277376137362041158770764523695928751247745584341084330762227951401865606221478066442707468341868667360405525354528143757186854220015472865835307665076381189941786720536300586481590561489841186234793543630798168276588244114398452415108167418071973867197211092105810997147156475108412624122165786596252592461473754557274993048913566558106059590517113794972321273567946094616880477910292787998038381689954915441081896958698645343486172941944492420832123664696238490990675300462314616185545078505288977707620057418272415250409458546997597063820288479532380454822543964428380706222148498437952350752685491112516561287648483314243299603056528762563477548020927865932140423019195070914389518466411474732594174333513390338576061047713383623166605082101531018979068165327887072807122206782100706566536088033912995790748659374903512089804695481779071855914354119529612325267513264647755261394206633981672482077501432750545169196364512628019257808073955853510812493229995970062881375745735961554245287530566157550248986007315577049363430193805481222598118214523618127394664267540638401818214651653271950443635611443392304459214164832956171206724998369895139189479362496408123152639239636909496288665682158990706960419882687322008409604668334459578737782868524720027829662469393087120039585631070108460202424875844907635287413642383725826675225065393029501486501001981328574581623344048847148996676968131507182240797121231117588943000007443064412923944857671405807300309759001026368305380153820177437645200708807970042152126813266384579440379139084891355957301544940375710398409035454947630753810001335586276707908663366651063276097267171240063761086713745304352405846499988507637508672906452094959699204111498178434530126646870115782315914694101059250827331724473687797889830910938251343584167052325701854635774309446790305717645780007632250532351839963924719253416872530127991098209037677363628400566077803061948817061725623141283620923070224242246958222096100777171649824899548660054004403569207570620139050548683262712063356483887443252331277514427253340598841134476443970602330552584192962665836929310696845447571428488012588903392960064693247716375656931990381051928367304441653041441070098553962156160047556275962611102530991887304161555025563201160328178091756972901802091280379073889884375776830495649207693151273320035406162978017917786716968830541704653022602439293267751042719946819356169440453892068334748628854911336363190180041092571449568586813204982587452553107772778395140091584207328284613921737068226917276503826426772608652543841716138432259393967188734233742504379978916015190784265028580320936399492760808340872774753186644491312649652689298874718417515708361266085976311430645051545901248169718892844734553493628972543671401500781838192637182207572207018156381866181442175658713836112666838654998281572177942307775198806536183003328675619930313492689941302726933392580866030238903293240411685250851979097560539080193728130888191692444745339281394430398208719666552334461982077699196664742390635971889469142303764584634864243158422427038802567615716618638668773390106614606381684167786555497486207381091469009135319797035431830231115298640202265074391978865259060974328864621044174442953218179375850473024494802607316622350721646638643078252333755039321021302328264658947446634984620968633724549381419655703594752148060804543770315589813966387626624809928756454938469033590231633460182232118794793558674456475484762348085367864027554835466020937817767829742156690604525115784193127346108711147395791118186807366628052574009713854804631997035949364116514334393611746510734107812276294950998109301509729532815600974518384123646429642866113248725512649165844476486783734570889462796882169877834835955196559430415035280259293725231241693243354999130585081424058181254891739959410628110066901019114477187213109144126666502363843290173028969982927573191779201729386553213169376263002252562094776098017856282923265559315218863860758815150881036818316766944626502111161033080547367765203326705458507510599001532760531970297191628212250519658812420340321356643267249166809301812916973426648372093790108410809232228180576946611209365118702982145169261719096556265590282201063954571170426728619797497641931403123674078291602369453758928409618611543649966967513738310506820297437194115997989579216302953822323655398859623298401101729031407040888012059373512753122118503297836016489957381724678438618923518124984501596910277982484268378188663601543513628219708197479329483056345765680043223433557581980416595209209468337682780110429752132603612843353252223286027694231937858973545706800824496685024615944987306568161070160214207197794758500028953421894414547782888568341954458303710429623038578681472699265360241140161511048359484853722012004494377041260381890868378113418019037751569229664364341586856321700122306836479352199810287508450886358130510254339834228603451565040765225160047910916398149870350845429273016232251105202951449848125088360171928968243788427795143298507153884809426447004119229666925970979878022294519667115415624953569560829620742448778210041944881720285524699667912363112414367013898428203286198865559934609653989571309157496375213497794870640646870551974297245430662794585361224026955507151313566130160942080021125242721470855392596258125582889396640050043374053038827101707593798623846379666115560851905682891725375402476236729708245098778158988339428016620042715505545022208320978852007391625253052606682877854852498255623358235858380229956574999389257919502034541849345993001295708034025587575049674110393505386288850670677854956844598158942219517750053663956309512916994718675193182208336062433063989460094482599607065594582020829419430225143139182242431065523619305908635662451221534946267009519185445186539316790903951861055382443044930824138640990688617291014083792897220401142756454176336255863902146253529504806602034618011360463951885238272)
            else
              if y<16 then
                (181076489361809691435193736456063503976310149262814069595620328734953291369773556091450768758405803865633064885048714327628542332035808818281268197531521361967376312191377971785579604780332252011827759808512, 8961223249774699619997300250374140450366161346315724237035978512520687252062069084937048483071999359146257520597294336615843257846492216548176977058205413710831642132909734102073122941493730382453448593140240316211270158652543918111882580422543246724462113197808038418318666577939621935732302265126233407332033890700415487092304162372430686862619639880171765524953465521603030231293491157191908091797219799092960765465421288006904341134751246371704288143188297366486820219784532654767988705827140992331069622315424993631025392104176900536418178141652028438746425020486118845585371977376462529996369173733906071200247556287520618962156267205577086518035167616791193605175477908877404763044538688227814156758417357554815353534688263180269194965777176592011906866211806049083553097495093740121038891731958588568998753696441252227307374436270509352364152529726541000312151331269856632825611695513464075709200736799178909743885538100642361398463646982827335497501889281943676337096865127753533443713493976849483865747473352907822556923240127568629810925381282673222317376337433932999145932267268712156564807400477540694074360327884140604169159955650795929560755664924317910611877638727008904648911954491270089792455144940796883505238025443293437931822790348772271694426031246834020546662092693170045715849173059061583878762202053596530700680801860059205997840773243000367321914214176109727557337392588734917970823026917455472990842628718946175347220002574600835027634689709268818099929730205968054953625203438389630668590819710005070292680079437573899246592045796036347271256592589055420305284475407638748375843958313789281417765311024637795770142618385651289492865170172743257023118983144136725071882013906454332221737875323765685771088570233456624711839815457346118458163005019292626520666028637909109543416925947196638737753680599933077053351639303778467148849322056738144634624064328663939672305952171096322644303587106098827290657688612601730299851408221893541999315975604462510177366470907272088565172528292653769022312173322829771407103019556848966812215489973153234136181445145700190285362896820120293202453668265172007796574268528360663478055095289129547591842137891189534638480352106693978951834449269407005615462980158127902077494946747716438772498823106476519563208851177034637092764272635355341751871224753028809235874130642840763448092943606579299255353685130228820411574685742240977881895712629985305279769438375937570467674181223067290342330128175391216893970360912890919174836500436763658684162386545621701359583844912177135456158811820396612061926679221739933790449198672101004871016279937414461458093142243023369570678509060068903403114806640088989919774415057778654219649792504183225258882897172013094750240614288229131685983847058789907639661998647026110860302816755958070351524262972831201342606334457249606108992776075214952200833746770289769907818600643559830992329600703716590148652090080486099602605041898716793676862919651770255896835121305356863679919601467947144579360608609450329000897282875385366263266305791491803873231125413408679165898755425209582377553427004815470785174723202295460075344096538253031049714807834036692661305380545989414797294557734741841705246673079077335289086227708790890365661127767986012197914515464866440405633324539915007635543129257940730800106024762949478986729896851221254187787297159227210875322218391178950265260205551471992856984437648269189409295831709638001305528832067488785143500786990653036951240416641233656463458412458737647292150926070034323173501883956229445062777053106965794973806375078103290622376344097898461655287547000156168373641225075520340747112364207952366006879488756784030614305044444800672325147453153722288400655069406919553727966240255069236651975839864218111722207222121051434714429597588182819104812519286542973885044855592637476728722804510935826740314328956398077410480827792397891077895597083507719166275554471036465501756489830956826849497641687985191315372424929361345182211102456611906278285627433786384946957801287819257129210992300178483311693978799701477423087670340471325197955903093176229866390494283540249918550531362924084009928534770891361196659160378231695514874442300213485579833153814231503729954700519774998873996470002933087992065143285541564358573304900801687039607736569120563315938009636931470955734964152572102077299287549468678874243731159844281280947699394283722533024975823251581982888184908714329081841474875908146232053122772005596691024853040800053964173032996260335728576914739157374287749650833744858791086979721780080424738537243813800475095092071175234043888497731111866701007357908211514095736035207250713322437400924487049014815490018542631325101591734562819089567098311335262821052684357873672425911651537624365422194465868911318546689509485059098734343879929477921393635251595001878009916392986755741035108538019283005036471642291404434074115305663055121744113079336385548451053248820523555301536948921030933190644239440460497370597063168493436541204559683530635666253555853638378587933763738927714121117170718840036068068779495496511641019042099487766178053026589367061164021497749608673812151015548020409125594154685487333228305479195674105874425308247711312553187757990714404748696903641405967907163809900428206040553913734247671713993627760632654221877814347169529869086982157104041648748537341583142332141483395810302132273328465664159298378691717944991086402020173300569156353009253876831349079695861278846724160934216878417648852424522481954317216646499312202561012796571141002428402516761966718856641129171088634512604282960002790391468257324157497984423993040514812946759319842916414355090567702683003989737771541453462766861859412967483707973263755414671439606574735255527942809396902721883430311321870579279077406860478144818817932235933007080976505495189845032722301525864032532732536741478746997813356778287407844582127210942908583097486552950021642381278482255704116842381990736890889597858104879193711883620582660265027439288007136433146661649294071878814514482641407755357356121629030491634371088017270415919730592869811508161617999355472593696911476732698083793851859291722929815280464063669191453508939514868110232782755409237032562705623634417426583017283780184372255740040417319011766161378242278781724538462101795796579179531037114581480254739544257842386325663447166171245573820017422204150103784352034253503006391151421214909970615460911688640086031381436066517716820032990886509790923980409081358325697094559663996521235715998198401903688060891663412989997864284499948997911552370133850062316073543956535036970861657531937532734143186686071210457025026465337815940671382969646335200149740481658978442781053780848899559821402687509331168509541384577051630581860320802924649103796870048184258903147217949162257949498738472078190741854203048314477153801080594445019691593472215867667339066097365498845640246405194325472923674461372659072375050244273807789112618488496497088259049641519235458079466715229406127787048842457957607033547702158947787275397589740073129505606100558585948236939264)
              else
                (1063261850116998377366317948634452769894047240204977090799805715561806232436311651791755685548756953545727441538204979524184242725574102442783459998130042507176224234929763356879344378689730364304011020562017744012050432, 3163966774790210011882905925373076171186874717548920107376443249253354074568496344205804998803763628089897761221819525393927767079701503592369841995374339299906153785644838749882421227621420593947045683436478703430317466783047668326008295704532503748941987332145931808903960033776163537384500573361023595980054983947472761814666444460545442899058652391954529333569234241979347926718558681903053580987656054333485272977086236126440625258351600882836444672154276169845163099895489656449979744473209419879189751704172715647939799396838237056618074132092838779230285046461710716534836708620964148639181097004331431541430315454245424215309910281885110949958082283622798977006822233616043833430049654536133593593072054425879569797088935050615759559835246260450265469868572089175792329982835149518737751945459996325940269068149971397742206225020118722418431293335691515036016683916493667981022173774592052227253325134007733499680170282908190967307949511336065916892985397074889838858622778466625127183274454501604872460262479898154454923646032007211530757594980790691216834244433227156326932780208802917081472344866444380082342917532825364007902990180967729505763432939561867498742781369225477307070270557206542745301604765477496043201004220144039976717138746519645844686892778389303248061829139166537990034814462795877325955125865167355051457824268532584998278756905668207045848082658260711564680194272171871474687913673695860989489324111314605623406239836640964543651621427224778815630819792890311901369508373259744562528953382906647653095947888264162287645240487956047939932429266343219667146431139891025307146686335835394117139159508868666732970467445429179795963893083423236317420706450577031751074372560113431319964735551719068414179343983460308993983178309260964350699612118208040015096739515897347670227625047641152921317311334564115110256548997725419606125267177876472943670809460358368257846494611046122679845857334266760202831068806425554980777531969346153672282568119499224304709906502094731166407416917997374492922716079940509132770967323120420627643848759673450858163570285732091974733581940127862158388932897125345847799350522835005388519188797273211361372079954560670354197298938985768853268446787526991223828819508074073773850660291352542701221753605555004563128923723037646119924475419542308593918217263028248171820359002308810626993189506818340052257034889372819242899126453577750580115029141377284341616799832991204077512672382299140217598065089767759195932256552871075297376639836567894271332109377589741012696627128493499083373854964167575686559691810163895062015416533333632302127924450764928153569340024218393325992034298178529362805756330613540658297518374274230374107904685804572128455413433679148981203437548353233720559515163435490920534889185257156223921138872165304010206787791099050240369700159042503351383316845485293517185833486559949852846345594300513384766270079603675162925461161967523646198047490860997166020984146736687371811204570592659496125228614199951246170596334655878846283243676951223629081101048657029072342136712633674360800810973824721471597582000282196271796156660817027294272961778779905966214262419971447196666098445664897064765767170217478134858707541281204262884118666249284514692922176475850759238003548527071890391186584146490843060979404460008546891848837939422347828655519568488261153215394305191092771976009028649621012843222803895905097666023221774288068965260536394284549008811216533335108245594994900914068474371174501399998919185957251589197837579250825293995743466427177510532099818691562120711947090037489144737825903013175826748491144766296899941190724673200315178970397851173905834243267873363787193996495150909587537374351210594887813015382859846593716920111075352888527108017061008209126475413071672162877235556058858263956269562188519759502025047485418030890312444926401441837726728584603916844797337190835900305453494829472221671946870434404457598934621546496258651951870078763813511794882949437733557758467925225465243089989505938979117712865879871109450004323073665750070990280827917994574225197930739898467352698857738437121360831513294055509245577068103696845053773802918446250826913102047652038475203302415506277404937884077855231749468605156083848534138306041110672871522422567469747660195225709661943262488668610555629448723294295361671997959819029485787137957068246467207316428921657890511383438951977367997044765866567688452839526466775665602447423255070774633753737169560453706200045393165658904138470934795302806116428812258371475165197702053672133915695478989133602870607351867649601874676325318772288989921755193356541127393421967370867847398176694054663688291383756520069852555904761363804441717824473746013159112713076417027816411423768942966884420208593958841247898041594467551304475294096512229178284310621394788530353714243599963321764416589256474519607651880034412133356897145494568095123036040549032729686501802541757001859805940743994486188643034118077512385232511042960142003756942905871049543887702329593983558105336314273574583149648124902252732031041479939486593322626501413700407696711940566230995982997478355515933996185122329372282797390047828714833032587998837506788411235294112136779343279082892086697240965922782971046942003628515369803290060339704025083290353621509677696997967726180748657533579975029552292293138927416845196979044270135268011606597147743528756954479916815657629693731136586097737838717984993095428166847271588309018144056444373701880619910991313315980443746603164627986560488198216380821748011435160488647174761749226444958962514462058795752429202491754702702032737172893277590887202375414671342057525770072678036899138259615739142643360830063019654411983764358844307184223644615799528925863014424802820725997505621897063415060913750826346279413814793897794746758080979563149589164847494522244842344363913968070301931887017837526986547026742757171362184973962341377204209730078088958679704623813001467205647310473975356456817624981107353819799687811082648136289870931499973125758436768488287053580212125184623903570906299225904934404883986944729403752595153119929776221478097728289781551888325802903212771782908312974567575301478571025122099423953207268899346905906658535212360709375110775778177333115497452056012465088373449488089298394893022325146021781867603227836214100267154421532508578856663809186054135847681872063772095471837843072278873794045244667087017230321504357957028002667636414868857736986574348650404108981247800220555460571117235726248899861948240265577339132604916362135401522136807124368006789611951172614329318670364009868146311193646606589820376657937676764166079747246551855112501019205425699333620565477841215652905535936191789920236856824970626639224050218852243483517388672596986536292157439074675651355384621930651041352956842749930718420391626579920296227236459955415063191866640611658053629253549017488628151963754949931685746601444040041591513254765907578547928420905376858918105698174324366302180128588447483716614825251991118887935342395379333908798219209039318217042177709918133981345716636254707094039980205719373534593102901129290038524966698917572007046001799364844707840912109385933034511820686917949311254008532617425088640366902639735512474345001210713771576868015879231670733995475545907129094859157782878132780400640)
    else
      if y<26 then
        if y<21 then
          if y<19 then
            if y<18 then
              (12482608421228162786725323581831421677636181241267318954508988150554591220858418822831572050331979998458313238097359803604186389690077447358284010405323515621905559709857354107936278047871343354772562339103008266090442081640950530048, 5819898293053096774521841899919446593441251323105317939828102443687270910370599297765312906179816147057344279717256202052127585160538094300096753642991790449462207737037509817151446602578217014329945994573354255208248654286949260908075474512321185342320694291644549408247300095212260089370370264901556963409863690828897335415515848695994744053998289218369298874040320913834992154537555398853066196272148570681098895775343367779292058132833708947315452258484164822044646772723406214692202633577284095397672920448763391565714895905929666901225067300040423824449771103339758221572217630904513614061476266767170879237193053231669033773795351150972575509637982176717672421644095558169531279563784186938622336278423771936627891530702548834338636781298829808199995821011911065045221289941865583244247129884248849951116174798025325030227615299279519325859728220897364096358835870363106861114350113424939885194641185549718006243767878400926960694299810101244274433692197979422473659098895878748096432056280444311712853257160516943923432639691436498661172977389914594820843927600696093402089528802797414522097298060314145492042420945742676612907806919524814271597078401900979989808929014370524485543732882640053441606981111070196740969832701392160457433450650266060536657210973455175955072239139317547555380004257040296190284908019987354603876705643374576653231010273217430115040298858552169254695363769378209196851047769610939787257600878452300927546600942881670588916128239472588397556382212691715828020070130511413259037002224111840916927829092541766047556396474238661459226044968900265003674084524571291383525226248233005881510187732543727176025706506225746460526626876163852541509575842323306070250796911444057164917458738841005381724566984097927826873271348823072381841552900403024168710837385992547517493290997234524002053729023666863321966739056423892399564104219787943672907357948031965307804338504113423011720218686408840371081095531781073215100897859424360102935042797434893735845352747222100426242140684047224075824624980143534363533250533790901295959772368415761736961718452917005013139463534836506461046580127390180483124791367071224852247347827157773383619220586555320508887934599446549249494084455660272020891040921184654156893170778224909143237323190662422687447354198073915557832864273738839857166435588910700534845969836776028294412297958169472141072034800178398722850867888166553461117796916785059117550155945606238445379302209088073459608124939837726171485591746939012383799968183976650072612417391306670824655090580121373635489871868857397465330881088309951670770635979243856335566186189144171533805079531377158532665007586501399611396360906810338101170991145189807658302842472727244232239064282915276333584597432339916214086592986375034868832564659542944863127423428865654162575292946793923396957921752486985067208283123366693785827276248210995919119729825021108866555585520971205295799466268310458527149412869613317694293882951144644441749016926269877332745639102837283936822381754437735352725720659911287932257980467640583430890937469313620261490025511910394678699889073891107027884409854935487049566779166193096601253531135648558996455016052321825416284810799902133640799152624137384801552931171778143047994994768569355678977931157353898648422111579848240522648216997522509655688303834942753565235711378403238138012876287601537525462563172794460696098735899135429203067788470497645343406983501334766500899008786674744949335480021341784358881873002919052588955199775620855021157827236812228749328002673300093926457899354359689685766311414915677364984985413889106355929008266457649881958534764809439470350320172811614292485664652982399408274256885855999541198262441281737043016615368519452702828873783054446238523994858114837397829569739896783449050284487086764493976198140400547282956303702634218692056554384303467874174585047180002964740961720778950676328734480418779087372010057777279796738218847076607364435981004407371944011855047393880309942494701960446744917028357988761652148686820144394555511748076948044838498308154013310548136511815426902808003050310772394239432999844694119805387500928568324159841841518176332836400203199595075177618925923092662648122181685804785173356265885559505791037442970629432799607510124407558311602586667661786859143545391355497334430805505265586373446368256549383717153775645314763712730518167539925905440692155182159247662178243422930291152419206116775974285252738194994349009839681365124543335761502001794828896796412353216822502675291624588020597466603457727317528819010672513997076773957210678452310976517424699853998734456269868372745906272341600870885217111891123888662373670163666094041958222678232052972728489429057770963690753424390904862225381285641827562607443749446436629510592945646260940099629347449897795376191869921337339691628806526012693774271661477902779714386383172415688893560239402513033239018888571085637921455698925330359643355165413917359011422929330115288873109269487935648598686707362367121356194689639268344891477207245168588524210749095055741007543194031985185378088661902831135358329578891988634891755443666847371159667685715677504270868619130930100071560100050932179822038473725928351618704875067705669377437352598458487264239498813285480257681200443558659297223676767315895010488306515862769721688736850847627020591447257506410844106125632073962281689179599673130659728270186215034729074184211502534630068111054014853040296041308678585984962287100497117135860781432767988600838997521525209935240127019702667211778694005533554728248777116134175593901004440250476021127908050792917080684281892614970647147661774460584657694066857617365713884631246338490949820760905427832868273503653669852608254896683377642899031471933920744249701933356036658288533857417101223090324641821824025795222335752934879154503482083511210860918332680006138739173229226400877038460244471590673558458127166389693821908372339639206313007998103127247049689968019259532248290545987971986464217325992908526902707520000447103996807929686662960384477732217347637595369227796154663910410741071165292350057284015224399825362755475687397921141885110944335397028623987610539187180713563188025370818657423267435462644243305959818974073248413718133320990863323927237087478752526271482743005017553670118454727548700393826432193422894728322155082679103538236317714983532455312873281166538354619081380751593254618218820358820714922396289990181976855760238358501009429146047813885670564547623771058976653490999869997713289354702518803488774646150037112289687000304927238444789999338168137894854020516875888253086306132850325441360275933808930780735828568637050647221302452789679628122811887158914545090492623100337441444603171156130053137414685197085294732207870412602432102329034592285752614330177426371897476414579883880998260157179149194591153340970172146473506732719450282876762999683029098324176282415169988953761726461136074728702086370476658749258091952701661386295644862082557270901738717222816895231910450898235564569856590770521791481995369114901299337575427296054958760066273168220661867941497559344785973784865236459079300694982748578308169575692572138562641645307555516110908666848025967497418745820371715164975501067413432256961386461985271414028296185657736427617842287540330944972806131769517972763502145291075802270173153358219086977240792343674246715713078834638773815695205095254155829734720415972739247629044161073981764043231481703267289674506169779691692451506155715318964509143907484178205459346338862718254438712976956048382889269026371749898398245450133641545752587079540418105957425969000296382759031997277844294790071220321549369447888480894976)
            else
              (137103651906086139367312421663376692154531737016879652070020523814828909193360171020055576183611366859899799250698899053870486542305440138127456299863511860205986330299888759322941693102216238143414000545826395730583426245844852944022319815852032, 21227795795911579354429323207152679593092285823299628408863994203578863659177071923345019501859793108593976938788769885238818955653503497255982884399117103640629059437086924668188136835920663336843953451624326191964610430571384758693521088707694540933280328361776773169916237555009939192933904708592361148761619723071321200926195554760846822658743723617343009118167061203583430166373793552120470925767441022493670552539807596410785753084418804662710417793193376853696682403139744398565575389012753660572563169204469961736530460979592668789966921111344020788566868812784131926455037278968062590946668253881171329232806190036328309740569889514055376858057272536109111139874309172944180732902285774931107793123888803595599457863422538347785322042118829094692378125670078231109154293238394768452529205460382084464392211878112282520529715120496738846306636557542164690153138286411390378460953156532368042814183002745169604421753913594186705027340838683313041624001348211190590271554408262391602836071154876982547645867506592057878254319385537476346877010511184934113972269238430876629516986031402524843235302792395389326992311670069076092503761627582236999837945872756697391607355703244179176375945907517990853443194766799726777736074077808415148326534288859750262645108540463962508136550450066531022489180323274616310921259965745548937319460955492319001895674877133254152399342711917107419184527318112216107685478166349928437372131058042815932565388784891990990826310931640155780280765395064609264117474756658894418676965997454684668649123077492186852382313161026999720731147035898961908558004545235512736199443517273208927097384180792280233740446827143176315240365878779145597281754198170101749321852836421022801084812116787650605731450586056750020016391637974686954337978942503078793751789911908375649477803060919201366592413815565810776486451761004981175839349455739862555081057971766696345635648683228619164122084434552964663236071467740995518858486012800333887615767956840904377741047269893465124357532268749391783413143772443015145917574145749356428541092756047860998719348932308817291026154495094829807896284305605499909376464824649392741338713789946093786074375103408199353366529917909096413456686571392925031723114925341701608438246634232388667660964477635210293173216391418269833295218274273672390119491705628186450232995629499468503477265364222640214302708412435141148239964172183081085132691449139580091527891281742616886086398769297277790487431117503350142878519193324520962174996982877544303838981246338645380042860886251171514838491681823252942982266322476274041938884367854176868991884949025491358467391475887107480631263181096339286279058387175030520829622739520393573310202968626228844936688387680679893718438533100014048646022301285422431689515219016916054268835842439568149349573056051580902841275601537455638518615707136328183432740002138495933385407960804895458695933723815094803175088720595228710598568258744736423166940809484534743598819052774305319899844965132573026133862414118979669620854181935985288995099287932660637385272730560926199232914248170614628864735658854560239152958721390570659895345827432121251155071274816447678863402386791641165756591585409484950748790815316625783715321338017874773326111419581370142543831739623742850167183857242352606955885311632100838464624840116204793618335680209430797946385534288207210264195767080980074605206261257129119417504451926389292796366461344529177204869591107639671941286367549542822413422739911322063054200890561706624841802720241940794437584521721786620361679058115888198408744958232781741356729795007825587142188829282507651179179519465743773723974266228839589336916810413026864067807050098401235251419580298035132482728703081317738295598401705423959390145193466574193817342099515796283558912330193409669451210736944187165295433613644870189521671907600348645585772693341182765166034870789293261206062166176557488095343557287668409049106841274201562918980271488991328438006328697980186584480763948359077391909539702857190635623566521768317652199477096493358120064012422031912129559980142069444167448072008235168924858443085978719626691309084602500985364879732319696628853107808968646766969846434835297161597282703846346980303542494374647301538124139658019623541795011581928003884108547472062426818009616534143904492014138990696856447780319057816613397210782370143467629715182301850348322668744503860003615713963919588800277874836967267507388224856141025633877885726058805676138137257736245448034140803616649918638684758080253367659713244221496119611360169508414912215153618492459906944110301264325638219595393230049120819718368698294255703651469974217115462713637127851663216481724806904984568026343433455293440797649613815634484706565131008918262250622499533775629791276088769202027253504304352485976719383634448175869493430192627892881815708854761960754499247084095608742349467996581892099523297621194881508588517908905505596150910249189482279729866169721877329513057447808071261110108252300462998298569266099303570194374758558603446198195627775716268155063430725222400052724149228131807743504993333490861255025706721046716193580384202850958638665041829616299522973493981354761933462912085696276248027571637307078372148209887220135194703674907018437726085033350030066459456587524294285089638890833317034137956391348551437105558042822772693578164102426015795715706839531197507439028289370510481765236320379281196740091930479720076815739287784216185487477008960252874119281169611684233210759926115606872048431520049909063602554954149126143803284395444431121623145504073318455395954170460693644060757201950297714579721242816424215883367991338861741034166333732937822254526236515004938227603012443158557798897688198794866580898356240299973689838095341131869743257452253691616293147234841537769292156798022964346313442821811093027847351266222192368820634700070452682657654465279310874330309174429649206484307968177836972706696564057853917910200773019066776583676472936749304231143074230099965645911749245153132260078575404586057864759746877936166700697814908762719481858906100505915367615038028606713721350563127604340605374387887344124052625844392981547433883675571516291033618746428853402592806398684434982985297240072396969817429646102434360072154576383582560317750020768851677704538590541148888389518117653422858991215841029212843959756077305558442879451065068711693447678200458797786929892336549443878751990517175358442299903371010079751058995000580672009883475069449568978014997687783327482742966058103342471835937757767198917417774253954762247810128863499125700006010651297632372874856141180862848348134241907653127897514782799500687611888552181518156055926998726026038172126334592888439938221506578057098199334778084677059264641605314029351312528360794316592014950147015658651929727603179037899717973122487300899842651656045821452122117603265199833789310962992666083720760748067704212760640543920079705917946245592634485742598881390194367908170899857874440621928478656315340810865069505970658129139398173032251933775974780966067287256125488641324647486747399239050262409258117556765794096139837036480324455587405918178642890369608345920569119736170266517881631406791626287942257489538062721324789515744958311520049511578842757449810310284545496601138588848964880971035287985910925103154840006949792904980233528395091369104942006331080244166120524518946438470421602973947917315516398480569490134971789998362252074507341367115691021352452332969731396858427294081393626617246611786751823107944627309750986379573041761031705473697511265945789016494166238767173738429646974539923539876689978102395990313020127538275200105362077250914084808768043720281739458808782128722497640447388672820448150962614356140482677491905265840040532263779983875413206411939185564881102322124838738951638646223842750304433995776)
          else
            if y<20 then
              (1205917594367074245010632050844915534478972481201394241306641280571911517730003830878074304339530922908820008188066522139031806303951711044366975569483195146580135989233271634940637720417608849486238294210178788738042787587813613812106648820176487279175663616, 22495913882923543360204122662850608674019961179114825265451404282951315697638834047202347743209976321261594994974792159662072465077115217204577779764847213663211449909233855126215541365022003060446763624857944840696473046297638829673189928937933867103052132382569930587914521608620570275929414728247586535217069719466804069476005222609419315909546067578019840866116553880347362597599120275537864691838643288103459741271909309042530723095099502869052311417851787428219139644008902434336432496808617031774359403902483136153686705029511115194406578909225937531180221128073488077459589716645491261183985598918194465560187460635043056982877452010732129712962023988814408078056913009158237447524726902801734186422382385327101682237605737418535174745213195442805389816381426601453985545183967420656272053879429561077771680845841247707323293312700461407189620533567133427154090282819562271734470391113953302248350599665573649846814003058428566226535551772522538401818806521583955037998784977311081736401799734785905436892969831472242622895718639423753728837447016365143088553483650081160681392570647269576014667414304321230633456334861660617803868075214082627478370649099583421611646406044315055734390233344971071536603900510589772045760636816301352074098228237885350177288217780465471957757910527145877725213139592220486742283216579749736123773597223852368674719434919845668747998011080026357868216897597247521148667952712136180784032200369599604002306450992313682215268663850981480142188239084393239833095736111945908371935100412381596316169502937050349064846720251351122469488041353699254043521626894392209828545595118129735265559299554026959190600711591632320868321275995113002830224678799177993170321867018506276533931024829296930984854163310047962495882903028790289621309686538034190286947292616602109650288930115887769281878328097855135893794521584806320460728800802972355353058774000901672468620155918980972761225467869562007712774790273108759661514447116598351874381550523950527503610746898996972701795962080108498941932521487323398628046736228089929558132535131899848933223905749593518085180331248906304641803364935972276422157459956983041213568388375283257643021738900474489736990177655208634645474656562633863159862512526587748726694864491534378458711245967337301640520066695840185554623846260256585922363232183463204499218470490320061240276352772857638402309457135558056694606866948629885163595270413269882839557124543132624845535403475968580985332192628515366926839651698380446618206338636056131763245728735734217450178892017644443259506425486974769278156494024638746742318230593578434524127779326700504982189325420555235478737401418892382585035825191532485478838765562348597413580217801752478701088644860054894721119290517790408876488386545947745520342024608563925760529620188747292532126234922745969751170175775432586287504368621751294185373657919394883739274119355831310813456422110836213744613974446171992996907084727499593870645152661694015204636631067519438443838831033277365546031071287885990587243885937689557161711412045101689743221102663533110036759374556052172513950632317890351558134406581066788775382445797692978725979128664671411384642463559843070419675205164901065272795294616289677936032266932125535577785875771333164217837749196404325736105020252613102302353810503620587664545637293613797906577326149355802384789092984870722959968925955896776379694630505842628330800431979864506299446884888734111404191634940402840791998318678563839254680770865866781708204289818764913650246902686431005980541467666774355744814595038869001454007732384845014723913901748268733975336947987090627919837545232225438751289714992664766085357677797042430828139389164330907550943733235259824990103287616475521421743192408559749104861461716994461364898267962990727011465760147184324225218106752285599910385908328048888364336217478271969219280574557521081508484751675264767715135618373701653382650117266414348968527437540202860231511311876151166387573858101709212249845896320763525916041560986495183054778321547115104885840987608781859599245714728436208854689147776902088454007917642202350766510435597816165010920630178690995277528430477142546342386818380421816793862659248328564211215284734209110553656407076162712772511986198691168209846368966783955110537099331120901092832419145006577535749675758368131763596947002712347686715420326692212038806605584748250186839006226525992961753242689701971069201541447922439664433448505620229393746350035352655515074904752112292899306020706589886677170915892877703086181687837128765883642664891271541724619515646428700767842406409108872936896028393738505848890887631083901666999795418248457175900189473424916258944368462185423171380427140481248699787413557443742208507171475950242563706789278631787887556011166763431825392553199727331205269878932436418246422776494495775198087977396661901563239609761882890268985536000135245928794322651644078669149750311726432235150440633567085962342346572768917495870241778117144236617544667556514158341294995623693028251740720125098970308618608132730816784836974170930941919088311939321203479457564703544986301611001478288089973819332313800066123581569165237847459553176844391789814715419599460234429459719746014609628939286017245272437951710936023370433701227014832485664576804255938922605820112291530021810040437346013530304859052997267485244338549486094487202081898393236532130816348869080454013977725967567323977561260569411520457900521424580526944642776170248681395848902432776170094749206318967899240474975014195704510059857359050469815944356056035160269640904994948033313640598156234152850153560087708586573425970382119426160128117823485706341861008926158085630736666946138483390324133147392058612032289870573373808018106042372534852577464739744821630406801551832660180322197158864396454658677959076449300706448612461221254848192140480173768886321173340171283587282660975028398772050398745565124929886609170930812406825695284479433663715642237473419179166417026738486966951524683453096781547760714198050418905845082417490833749429468333599102677112159829702892871717831627184973455515282670493737341809480566974034655324988903449006499833352897145361029648057675049443620012858347145439345027569627986476475635211432944593833263301062627552153966820162211881928487054753044612437541347451995736978313530088411960300745585392535705733753852646642741069248225369810604182633883645116186296950155184322206192646344034238254235909750991721267932183951371758216224221270202343489836810478702474149026118733852049648041878277329654005777297118422504657910459634675241815120573902939922071832965476728568960316096847294853441485631785820077014859440854684842434396510021513116421493799945820973534983580407710349837662313902866651779519862187044913546647926328829835972861506612358781008670946496871215715199103348003856967116435655954678640486473172734627065788566288122589457690097059381827871585845865097791090865119050270849597040416113719751280150543718835008102654485426174369643477495638005229614695334997169834638576022480136277207948237336977300539420780357461927438578134289950174422658280451731077658526000751557210671277561006606177401305935376452462138553240563304742948922981377843441638616032186181093993146576414492636476990929163521222762541591661352232687463625970594205482223750990156995447616522945730689221815626680949275851427046923106399667777915629144180284036431311303873545587213206299878374885881822838623555362760665577192203153235354713616131822660219039075695838746164883742738697956065955692183700055980855998894139307753333658666854717738090793960525532450882400034940160023327314058891705996295598209503837874527690846350077849210211393683017137965775305660964933164837605565390065572208762584136860437589091824534154310395367753494685345506399748234375178907855355862475843453094723584)
            else
              (8494699111125051657600712954633859552136953081290803298191333863797819500661920286451491410729679946531397109034938161144306916855479172060785101558583169107549156975739578160780770377619913585268112477659425770303548350142073452662012732480835805534056603548876113313792, 8888267007051018256962130394879354817077996643937502831715152205545750217686221926150119473978554931207571800544744248851023303039183237167608970052225010081798025882219481804209296594326372268256658927938834202643501356837677770318247766630811998193670755886252380287279120328606239896671149663548414148548718159939308710840730730634779041594179355053432124180698612181003597377502275668914454598842544758851816813952915426723316011000643217570095428140141529344366300901996768663178203681950602610735789438275397882692670306093932852939776136961889351398487361664353833659000540907236959608514456573766912856923145851351712847448236330653247416543291455457549578297893103601823981610908880972050745957537244578562711046101455319153003745698045441075468537520963998730345526578598058696062778095936811836364079460396649366736472278242430429996197511944599967004677156937198029009335071478707335101564018262347373561977688431478794827339962477767954696530584390130807684131364353236989588693234189305729789991538190961184979879645918288717726592004157571053202736301061127167094866650777086379724548813348552890013183774397566761480916686009535463763944259538680754941532034750522003207515148511242484033031630754313491571261366637566365401790711820728725161585167421604513961653155116237484310680841188165073640730639705458016746685096888584092660801317079279732526599139417405283156285919206968620648671477830282490640560247831514685450208091121909881873840313783838190141533099100019426913791401869293835234234550514380610750834727973853670067894194268314734795986318253405239063801933798903262476139243187870568009852391651542749824924173162095201000403955252506862658963130719636787165964325155870430876948782902981158002024059186334185653930756699657703814605179184135157865266266872691067678257743700249070034759041264726108320245289458385676036468315310095966750071501428220554379886454663761562080395886560524302092587212833108208293419812221206543211321938531423257918718367528405547090460525080871166728834383720857326117639043023635489530452801925940486511622871670291805638928894654276163648557620092207624984325455558099438531371011434092395043065197872614572163189291009241478624297341218022409613748595387797586440195411462810692744991894967710207722108712169217809425097011450537576890903333330628049384604211763565271937347261808370169044391145382803012977141238377410517509330741734182795861554694453141453699193601159615813654121853989638386896360344418064480871864855353359753920712963267829327712372892581666256060834663811310562448703176199856658544238303597921060645595839238274515810438959909654823839899808693367227260463039797396942520725681810786952866238379248718469355462006839272225463278387436683282525870367345779223575608628951823952980178816066676176342919231175060600839396701434811763123187110258836881071247984386385954674547197354208481486187003281458719469191782792083054754777086088674252950628701464490036107750134507010661772825320381936323807038002479766927975449401735413338764402429361031439366564526951715302477016564516256785522703768638620622736243329926851554562529565010580326961922692873982398300735956709589925635094909259494113219493315714251889107467250936245648978479381279413584812723058378680559106022058918154821694888389808094310668645076483625980864593680589131667926252266591446362399289217621025004977136466364784219301027533735267664169188997598417336049598180150013978373399477380939749093740466971617470771030417010662237734171115899999381447834869779008657725807579220815175420350129942069210798749525357842280034415802357479691044456355537510121414754972169349853566544713519037920154969833039231304478238882398487561100762443846668469084598894134150365730816927316308834317109048132969293337538619827966674628718782582228695008732577889951856352595103076814847795190064195151426455414182074131385910156833190500986737589763049728015428696744647037855184768450516033048723540743700416175082007851844388840719733857276478374430132932319437680697289469354851084106834906547037631986603539117997691469584273482290756246114718767818606854107804150827311240301334919471466854977801728401935633682227801072699766737107364495145655416042102348068182179970571714141716801230416632213898760096357140770409853721990412466355638658993949947054325053649508929660869967204693341099711334081150741884292291726428592637645305502477318777041509013355733815585369610950951019511740118520762110904724977565814036322792633951155618292979542833772798430327737977522210414362943113063487899846515540937831810654713501640567570017068230107936867945061241766111400822228257957952427531139409906144781961371298895484403678776429404452253253978020529696044575260390984329821573520622881849215925645684730788244141881149446899293869645584897110978155631195235262895652618076744027677197462888028493790351153189289921539440026579115436171242731451278801298690286641752561973196620148330906890517495505512767877983179842538992424184208765198568086502856405356177348867483589491641381958238963754863566445843626169826908542102649473006612197070393732591045178967841713495882445599779212087052244701402791724322032211647799435621958930094752714780392842897146228427141446240872148236575893098638422669022839214685873038435618375571712377205212827706893888048065463731675197367625661851084167453166609632544604451424487384705762659571712692698240395987182117402807312406079383969676247079650568072831406549866451724584327719358690555276473210056818682724650663013123087888626925903500106046922362085986436167458093006249861314775119053058440926498543061288308271698351303306502745452925435199958629708582381191052433880096682935545297145500757601601672414029726293209687055661266982030223456909762733936189154775466064987389571963216614735571738166255654456424140737169275522337080397359862089396891007201943428201825675793691614142533024348377810396138067157623578462635261739860751850434425630967895464959753520651093918843773297983405271843080105985778447811629536003830032416291047954772966016873388038457983656554754088578815435905381106063782215156801732747849859114328778642861051956366000936625446931842926738875080945622111616375641600765303534282571053229225939955995063599119467573240516821707013567872129873931107185098678738207255170461541215535741244648137034314466861998637341192854053236486341158592104836362175790907372668936294778958872230129370091619660889491892878703551105595278505270782232012267189434057072111358422005295793861083558271297967158830065169837496469708583899717842588826282765131094197678092969762238462685749622809437559953587184082196996005906528006949918071862888177358453275772136385520070680041384992027224248709667409123010012822654797202710932620122604812823553587854495796727789544153434285675984811846537935776442952504226904401187910698522741836154147129119585770885472058224144548870826599976116659812861003437246319782889643199413892127368452265252001267345141862562480540270113377019879132459338087133065298351126464805394451941044180431240238414619329430867898582024482691501077829114055107762177800387167484297274053684764773133538271520856904332539778289574261716023726767853088673107136503465047180987736801098061306826213937173140895426546298614133658534893605545692148995575776573953508233542202505513330473751622426164991551009239430432699895154865017204940584277499129178529083169155913227862014954354825526747289543109882306092175150745405587904065412478750748723660351085893928476185667963181349991683908706792276164071267958960405093382006368714763601105980665141600494985429182469883430923512499723204335314725753371069017349867408734579580558424897146357348897318092126326416044931106206402080534874603320823852283503244665026777752375614019203374773275464583805239045519129100147407056769873749732477531569743060045734986383360)
        else
          if y<23 then
            if y<22 then
              (112040785075739252664846041914157429042452789502978700492828183070479667257364899133186029664083647912495496611711282091402459588886819483917125521852376733954335912035988955073851025875226572654970708659141109983984522402519455038780895685314400520441007705657869532205562790721355776, 6500501477101064410513210333234484941278947922188445053278899962509970206387413777542244459128090263382269088828476218271071027919855928568780992941492208891704954490168054736439206467684371659801072467016545477422313181651118783822286926649606195848079620817219323596526640020216906586034598552009874547583217914862295798975642938354023054593223186922057264526980907312969510616459189100908133304163900108383661543425159394502159384430500477630989609371491686638229711678220360394042736675395036537568761851759000704655866938174141222511136782311942078511570963355824347154957812627066500559267222166147969481229141825177519239686592768209413629092594914648135578483584805187414729942206482661477202357695162865732348302569971777747601061388238065247740811243958076377751646196189007565691135099775429367465897488978119791582307118879905374133446388381376560207124152421271763583272003685054826098190736971742719127644859484445359067981953479449077471910811757764740797461069286210905313127030191453198702872966875216524326114279959808891473636369639715358900871869039051474092036961439824718356082957089879784550619221290287296024626422606578508372005954848439126595735701358830468521326664446028778775962403483979249079739848012507852497874301158302984335453360698036373529301324848508901161623517961790984410095994232191278845627325447551009689574239547219670252511608210286083524052325815011068145854070670742168579863144257418629828543227318385967904474736465101832834620064388384804177670645683635747805820395966195904624937239891432723909658264851743589016936840754260428974698782177715466947157194596424402225135460342792261275711721119589787067603603156607942413001234203657939108489161583584209784001938241841995889382315422000320095387313519045457468654948355270912899061255039727901878588469826503366758139580616762729955873188407577036093676708448513205136133696677553760909448349958775578860938977827763469912253119828040283033877831156845201937187438414029933513028095341899329764395838107850515770083603065225140791436654453012650528893017587817392980157535441860634883348864717181605084421415816019155865631087017525704981626397330233897440480767405402413722091927213968023269000316366714580202096533120489981159764189600603435814862897409167963086903706096988730834114581680596614140966563276537110764752475815149266006581178166907795750501843962364673725596680529847463000400319803610704657865974784290131490132384472184628704081043959610222910070467400704586794371459795777678611586284138219859204621026473661015870601301916919728152097168048048772866690679149918042386929296749553211480886763287174801682902433877132830877142970869797676049758719942343866586322144313175553443106795196863514556326746639245219562900624829216190990062685931829365768689519696269790461825209006275864686019929001346228420235792295485230051143086703507414314494359307932400389151125608479125456027597463106944965944438679451632326122570744468181093609639154181357521821480479314469982045268312899503262613978939371359176110943773696734457589986104780589845789494052415551342388968615717569370232526093315439250332697451944522149419464889311975404911169831197765427571814693621294906577386805019283754977667015479758835955708338900405101213173769393106708093583468267413975408702872917269330683905650345919301187464418647522778355972692093374741611528578126722129494034477716699668736207749862119232645663593370726736326646496051668851714858153453144034803413212705070718932111477238062237927937274671312293626003658883071919225630572464256492364284324188503014195351143812205241359930771260896868807780548202740171832426767565531916077487811296143582750602396089289373032770468483739751180042749465713416586985620082507549819068783514450779995778964087179491608867769240399908363646019689418421792171134389003983566619807124468544641818054891292675189737883476136208868213033527031904929899396754975395265352109869561054837867637223870270808330448917066334163892217607445197605285867552007146451287727434674463347849603633983917794039916912315177826665931666725246046045935038747460122216590265906993305889038076044587717168054670579788006555007714221454928006999471365921094629034252779063670967278457515685426248434228146542361123334772615004521007257199158754667574365718762344780200639398706247868130177259519025968574900933555457381638257816821847045490993502525685942022164594237347342124019805428457754278560818155262642302395046225246091591314441270855143994492064854951250500316394073453854024302338200585038042138517401170477175142525113338831369431751337048838788989183645267178626191359383122566838799291155658043680693009353101622910753209822032320969581925436300281373847388620932163116203146423148085149038650309258545965253455462165311673324662155419926515013882415468891600120708009303026515581914467168539341394066820519284065736688015824115391891895297780022038617072361295839383004699089820980078123106734054476307194468823311143419625049096386196922374266489061101625114320729838671768470610897576448106250679201130688704654962681238209603422852064463919648870547759704950384726100775124135826066639172215905024517169244626303264586113988361113514342789245802787912294830912556455859729352206985143373611908370464146144674656461397614221203398613551496281603043228734240157483683399790547551280889010028397997907738534342296071361768065530994961667596878669655065904242582521973574495556205861845376157858123186258058098143537585926069382365087130778387055696090598226579122861895081042387045045696593617980021457570110942531280252717839506600409326884458869949802964912750454395892110311857602777030322681494440587621137034980941145036909387886204947524399176430616210148021220210353549050533745174792006176753487301672563470156288392708120460701918117784997424724669406661127024047954063090510414554802355196552214571044609104165012114105061468515808109981870059215379332069582829521136647685327248498908776774507089822654306944374304952172984562856673140301544476031610855471848079335806489457314509685330882494412489037580999778536406647126357421975638550833325349518596850757969629316505170618615210419263273665117146881946801069518944156375278916823387239734758283995734724572781999131305959799223647630107500735314249899212567913533685478569442979203772346215697419218278820710687689693338040196022362932683099916051499500289072107774317521692818425279158470447245953859468158309833306712906356653122341214320902864412334518067803717034029890888321136978146186100502909660885212616964169591509296865665937403291519262031713827798810056864270663263066428840774170516214816764598751949302087977868146022181923611098995756827497844204182996038119362519491684299783610199507103675054692295734126891905322713675090959166418975178077199745222646642214604404238275508287257675211726938564464898376430372902704885383245386404548812943950240670005730518455415860344144531244943162339577540750388711742522108189847242010675854257406051146313695204183855730784984545503057415071680241150417425666916692012255493787566237183279228298153561995165945894106874357988285009109746344670467449545408199002569782517373629504212860023596394298512254326456452889804622529911852357561510993393991832806347721412495314261291729483207041655201399470423645887993198351250015801742946686238104891527766681973127086921763549728537226233118813362517774195936631033823724225175719770301044174420016036064491518138004652008654802389464044489718862409079461571314248181753413497982847465912800266652205563539508374633415430804301359488983703764373628425257596755936116176849508052410781889600217399930043526920790965895751306913620356062817843068564659250022342870550833123408713383900661749456516971753042387755873911318696858762355886151849365425496324302337321761602083788025058260564845651553449553593456916364292762341084797509076452360843483285078423985018472399922765286314992022230925312)
            else
              (985481016971521186841259745824042737558265123821603475852563596800996907506675923809997043625151615577253876751563044962766239036168296464220223773886007630474949721429610845113608698698209395411525026420209034959521931777422196943396261931152528719378310059000173836323660883838342975835989606400, 11840244638919884733766033390582065431047613062785119962249636736464979249222470319268893520298847623541962278011965196449275496286599915521750551095636846586373259855425028746595484324692351702969200524056904872852265740374991384196772277566919786094349850935862447092129092710377342881013247392407341717026923851102846893496906729611639113788760661340933838878654277200346862255674047699538514197016069968769513189678766331581698523456409903808591836488013737169926498372392338675520273506384424009231500387760847751231955036560862133705041722869368220665567762600957256750653215530565005140460332522146909469729373095347979182704351576224362636364995836936186661908399213954620833849260139982881021717434071351725987706027613080836923253450741887363891034697452049835619931003132008089575897903787462483698747265361189069016233604291204915807025474367489806033113298997986293008516328980391212714617029995819501713039274561780767286739579850393066904614243595246717400322918629812298883924520759386735711594921349970491951793419507073217597760683433874225899414756627876383567375586543599039575334372601999970046724486809527005920744451616571248944677300547595471910807941821819155240729726602761419316596174845650618645553505741010943856574940472833256048143972299271141277289394692897848502582188820047855914334401923721935968107992272188579049483255776012263348327817929393184274653620131213997911610931242639059696567873599374560993150863199412779106022226821017078383273831449164444834853295816763507648719679786659970388106362812053923271582376637145864058843370085860749481538808679282799947024156132765511666069599825416224300807434205178784461463117877772592670516952094699042192729897616020243819961580334489515499047900715922945062910681092632687981035619745332936558549654043333232383595460405723320799466569594748540023891123827727323707075087700865606776124453361549008355749398118712665786325426865454480342649713708820002730153303181492030795819498955247863622016245639384975444716634659331457310672046415745382049537016156858550266806930703375345854801765358145250608153196010012738448323643143700671815165927207952919568898055464048252277533889035624705896532664135016081045091506831350872087903511827586484856978123304030406567115817286992801382455483306351871488542801967867869490747464152751674717783627617096715746457241884209115672875944232309850773754205206131082340778293529852104959220361797200770180743958961071758440637159035734923846679997838092085233899585886237680678268367108756501659792253693165245171257287264567168873012883921502291149092940206305855674853522621879393542529402676875210570827820613688978599568086409317597256286831128879717445112858653167856857298345804267858974471642221662658841633084789909019479395138409799291712239808577158655179233163707208382571294180473147031218493261103317538372769452028705331505606461538777459485100837478384740148265568163994109158886757910351052969379462533987573507104043470183806758532327437147185591753093822692865866237905233203804004641779271684650783664838904247557405589436619208097527023066902763994075146831172293609076235291060851735795436384696245662737005175389941629802232651899596986111879283300309040505027870304862358104873927541485098420716127492024673892548997849118669173768959534514236552956705824183497293220255856765592840486404332511326690777208803722161280044580115827765684844850695105926213868328681168199008548491359164948934224838244929991790455927726155029330250109494038126242791900138787548313055783905995465197309505829037570075644701795170534952356827764711166863220105714638355993764476370848140283683219975169566641628321299064628196152334790536336306095961575617621496768329729058367549789889463492370164039629272249936254800264840181990427757205330329150111175034406204667202217977492574872678849767930840100693968819578772163394842115935613850847621047533267322622516237564938123269859177588682699196744448836227943279997036945894339296110482483945521405380707272021175634330872726225067712347734497986967962995289843376936890234925126395509141055614720580736640105191019222940237365854302426454676902700685557233487239019906651740528821090176449399740115400687563203187266911069943709928756294989453472887901579038114097162470647335007481509988322621568728861258910715387638751855767907690858193911883113058438780301023287893221489899383253285399852752656534865105455360101462655593236128715703012802695383802301669431278279200676649305048697700596918721570745325185145698569341174788264784998746122089091780293748117308999592631317954305410716087936610109561186703410773700038597987323060595447320570481998571658818742095218662625596622275565112029687043144642952223867072611424584999204677776387855424363329423805376998676988016270165103552240146895520667291571546600766475165016839839880178199217070099852416162429031233900930717452016753529811494987110963077162066068463883085467371330092776232124954397907001941064807455598790513532795903631087581075064010964818979841598601591777581953817313616025778250853488823003581353139078542805316610806136888418278054521000758283373327465768049998529113428861885724099682878573398475983766039099849161367540525413679651285322158700400454601863321934671578749936371765000521561341716337922107946597865243315830057206560082365938109479567254693017501416774418318583717928002429792439754112262293224462414879923619764333302627109230251992903179206040416407494422333914275636903325540489203004224425999009162693472387392995142463561058806286190566316278403222793540618129731777125055479186141137286428673691963091194119398017144673145386815143550039249454282180810876235966478336550108490581795310986680343888507732446141304408725637350015515286680410593157014832235276575995567776392772544128599290844862371892689844743066650935128356906782031746010568013630031708725187897971779599769766192891744206907169934567643556421323376510480241966336147017298851324447668177264406758477903130584825087917147644128720615805337184285491532543277699206913537046082204646003493528778191120978631510747238483206738320400950193204721197203456583657570687174322965700343274655583785001903340765120826369465970495121537999097797569466404438756180134238703233852949213339523294364048180434144326000977295111180232066787789139308275743877299774655656712322653999703916874637227160681241305329752449402364844524877079781288940375656867703908188253316786566604429914846221877607631778674328446856583693195876640704389252419421033325011155171386033038661029452012522013734733935965880226737175508813107814228224886473195382699797540207563280903651518501831736183905583157299623969374464502817335060271301311259879548444263240094823926924311047381092683465858314018876151836778423413360976138110482210697302232284248377290614187771331307724734404011875467991776425662449156490904350717348997029068983679980606211323531353479011848365906000557899612717703204565139121421504123698048421791290435567274325959258144673720023000588164972991829968147010843535245248070535864269860005740513793883367622781948314511496219655703366699814806961305896662469000560628783132077670927463953760608308281058969796202644108205830301035594023563486852650320958317468597002069520766665262881801389356976228544460694361423809571725950993912844047209862805720788400157011874563865494116795220941520366169988821943972394560880552739257992303875248241436059090538277729993047695709578577451667634748010111798345397507645874630487905560153699691091898989214547854659739129700896216952299374867540179006018204306895461229373666552744867769187011001418284443836435705184578561949332662441793600288098888294884493097803034680232602097113765629332403434081908906062527521885006925406774446697950322529082814717014834370667562141616540714492714568567484453202371234901419458788589568)
          else
            if y<24 then
              (9398694165683045646603807484509169920982743568266316471459982395166168108720063134287089705440499701865700745626225819528285127094330498495941278381156332998412525417281887020286608886806920226748099984515241249281026109681518613735518510787857939504975113235633831830622397105614959146547548080739564913295360, 603615795822112997531661688512673642161166373084238317027641702119788843277893661004866491123853703752162700257435393841675619920025744206920886161443112964181375548569562145133218864680134130537659438016716144219693117865360701322616858681262333294089751803824935290793713306371823495310767944748209284920705199971058107110987002377891993930957575304186631214672161883127853555650321166327313466113689845377215059125017383508244736885771288056371273392533355141374567985654019974448840698973209018194367330191656151477251842760171377278597741839508142344181985850943565417778004905903619037690883008668949933279425042432443876969937315483260896143510740002282494416364169691611738512894480459080693238065579105309087113757225352729450281475829478583852760667267959877778332217970040368199176888087974859232667203231194467663240870659299077804023096642050423664170662818187816376944706814018993185052175350041451121207906767420891376385688788288953885515245575095292673587696375551121481931177332867044111827099469352122970072862434145251296064812179248501839879044910165586814183384980368214759511391694956628909751583808677045333008838863401776657755373727684722324799364470515638237743760853221626417077482344822191554190323091683371304870804590346856130590938181169957764959635842965893227795301389797232197967439162299670799890077200147283069083053993504732377751620169124842754329398650683715505716530749793547735547439925801173941122642805423154098743710689830690065418726703711545758147822082555565763251353639262208446667466225426121804868857730450847582046996477840584718478913639190337195689703910632697760541014934619849127954893878826292156137134323376238705050247990873707897474108099929464210665946384712352568167656976976650928061080992911496705301679095928326256264286464263094351536817402096628831810757008157525837701232431317710198865503462396679255419272393218625011455726246302736310772292913943471805490739028357470988928775863459532466993093693975777816771471084004340427144962491728517399444335459118842790515209837357570246947770999122307324728948915339337621217922857211951754678294731748613174470083290810226365722142837099787068117593211141442488725532038247668207086220911850481732438975722413568992401617357135727323066988598058246307183378710606934799195645680958775369652325446323391729858910224048554851454133529501969702113402134446842157294469647336156862967975839093302253106315344048769748114735443275772725461071645000287062445927239238351396804231558237802641540742600547621842344655317929416296266766060431362005875634610478615617290622308715948392476530966483543056418778002426176473835972703690806029631009176341010411089013217949939199747956290465125980472652570448086764820223826239412988718077664312554919136861358441044254461740627825631598272192523508578163794395851974054490522401805737225217587658418377548269805279356065687059688677219262408171012105806099577753411499793070647975257384861388279987687434890685370292607018591806001866921301508616557911425319897712947524997861623310179335865872132787171948074819011887687615781851761981155347570061323636728483743119457942716533098391339712415335910725255807864383760843691728144933554749892760825171261593155664048106663148402133305603322336373855643645366866745080948992574944064612748132336051758773953306301869366657290235860515793623744369111407459006147259704796982401085602250158367707891513139801091905139650276484970432034415909711729112437176718602865797786591994344691888439519147331098698125094107999658096034666155271278507176681577579213880263530711901803109973150001447705314525608566667218525829516084460417949808704788558464483523429814194753447818033253249177005059734992769701067531966495516169464856916122163827646870852935304919677412471483135175203715412449988965312363893094104786790548270321081343752041378204062927480811968574361943165306735358567315378880161320011759404208536598607294483375827702624858993887507957481741938500264595045290413711385546082518717182941972415376918820835031962690539281304133446645556332514771887308323450244300502520656838272683737484439995483327333129642690873089948371089459268536671489792327520975835392357966289708543137899860464701834157701198109879654652622443436020867633096474021540276146914085057473309382322941471213288076681072093136242446069346860920947164316325000593597074149380792364182670585980761543297535479986984198090907018291870651441835913162060313188922637741797770950758480307794224458066670903145960553950265855719345822229204107963249347275654350042259876416829788734626962857377398712979814546098343680020771082919908783090926508537746320744060873510799287128720513206223580730853085916370071068646641825848427542283746171557599769721369818241814329513603611359567543602108770087344201515521831563650931320768224899203628898191724617518505651191299084865869834637228399330662380553008289492374506474576978034303346369232522124610871157006396120073383930456116874700929297063990506678979295300976814204134912923452263464112760485625933145985911179651493757569234399337117530283048806278583274186609246196733459552096307330453720676695456540207540514084044996733281746886986253518289201670396934187594099113332627284335934365151123680479686031387390733265204664203307188482206782458646307324387504245984269494826643464414016164752084091365692851354753102242906701704752943838362514697520616987193752733973635320940451262363291761488565749001122811000115122294415691806585481983940112324463840847452638235370534270991456690804193334817876446919197609410825071557072525760996834503081131986291279352903498230043321254063857428351071604990487842991749527223051817305355711575679086077031836487968383990583857539805382270349196354585756809556979562351752608701423683017677277659328554097261354476055147160393313248774706558627940970722304486146479095701989573370037508529449369021623565917900602419303091275838287284798284163883352987645173184621246039211462951173611940302693326746432900271428218173961018218064747382969783691430530044565675852425423360185530683641069486240021935887312546673574807194344164648095278578335045330172507233984124215545625641659947874195982132501015335840143987442184374788080219004540772396980701329342618477690056881886937548025888320742348922773442305319518752173643722461875951533646216082067178401312851966135733551481217949626145296519915302511481422068480939975720080290072667538886848560092703409351727136846687819302776943825363983501490967697684675563464244758091922312916959009087553784161733894792297763758554373019981555153904789306648692099616210938221126637930733463381212855276349542732807572817180745593812107181729494104136579619688261614138888085729499259032693855686832277664682719200836727666263830849503234802783734698267174489626475310758617155871988918992858672979273286476760038953611450984498639395618520687107437924177504683930870060288365160169174622565965374053566938861437162493983555184764767817724862464923193947300195295816912604989031308393510751102574342948883258867723922493943372493651874405422341555097797803202682956868327721663231787975846871730192416239626065766134722254720906346017149610297440322565898410989991432781541213764979385734359155238354482908230632996010379303710486645749245592628192462448227256359326236159045004663421017835832612578371890387431650157327189157100598852500514759352428045279972247926987305155091232062491643803353411474932259248977269206265560420381216919028529836980788733996512105112266367361569646303030930989678503342133352357247856091345591417347371391284610708926117239391049226162922015801865964958923603736220853841874579812940924985653179444829381686357433591261011419075229257182835390492378214692724610582154278661672435959326508245875810784199915777369700884703238653198324448232005689263186051426023452166729127248175108048844393583706123378418098946550253390222456684623634154340601322493792160275872994482817910794092003234293709394047775859496251202339610923806209811311038429518020719285668243147367677089015754042807108753162240)
            else
              if y<25 then
                (88996864575998618023564048454095023138544328797011262640852569196108457111013336798547504741623305223704670195221605702576553401248802383821993926987043543064813053519794621546783881049354617787653717062442156096464694190752107390363308806998638947781261641264722201880088226341566330989033470659022313493857009635997253632, 196916552510682109929607909907063785879565032704191794663625968075960244348536484153669478736004042678153966305756611591203977066876987151395550360041176626779450741115212950705216257555011807350468820722162950169952898612027286791957246285801819048424588945577120650736595159307930612070820812683135533739987328020050161431708550824484926166413674216988867635759175974030205025557199020299255603181593502974024084128708027644406667336489026318786902666120639875956765203775548751027357195764682747136405794067082324950004511305005612168457920449371818650084730473568062761378753153174876771562387408790238589039956947595907723532923337625043013775350622938425549996490261308412146339626884317545207055187494329561197301892783869562791498433997444416872502406794403843170752736462960075403286538032592642596488264809379369565415897808778803861497135039073441341844376003515645308247741683794833587545892725405714699350029099194210799536428111231353330887074721791286895418213614923048898583282566847367439588710444963913473652646969682415339145841730309598270752693686410488565668400430986062110762293371009066790350846230794895195625071966825303666900609232499249119947889485610246715342834229408544966964015906390883599439064453353991944514530195004043745284233040954432828172753363964058689841887482826508818793536456387586197546595245972537951057929734525437502837846533839468395451946805208754647261565085266575346141176806110710517292702085199376862901767028699455914248200900483569980323376685918588323446926223276718841973573978642491270919872663175252364886963698946099877033503037962290336963681374452060807836447885275780638706931810764448742347019632310362405156727520085244695487043412802357320814393374298745631573228490194443885066487436460245593108701118665483099375889510183284288484819008449117614846738268034460441785585608113369768452464825852455764263171518766046536315835612866142721323027388689573395937382503244896489225705638876691658110294672144695808657248897636871245070230654157907164692634685140840723381166398100560554424459338473585074453905219940685945360662616932815233840887018229232762233267829208946077476351886890780836256330307112286704733025102403943821142783291092122017396450994270158980150322390971658438122710393551236163952942513849567828232924789137778341157609912734108911865886422235724969430419809594489775637347586099944139294102508034011421971376470460426862209484651647876142529192645911052219601082603889897246249308497187640108278720106945663264213917098334490218794610392413525347595356174794592777677679732503344406433774570607478243735855158842069056170294040422563039475596532522638070641021732754847629511531023469432802779574577209534749305087433149894012117182988707427899383556236864032394869138995821009072048479973773293339437202659137631949883399622209215987730021262680919195360089330081386310057679855609612065475082920648522499406910563483158235803754082248852993536639447444902589981676296838569810972972245989592659868730565920007067866061994581802721925615189546754842915479319278251596359596395537570773328461393198509837940004023292531754904363310925726765677466442852117900006674276594411264179399736881840036154458095108399653053299474267649597819019782232850106411572685232883749048021951289511026035265131625469077393531349055460157815192530445705348428437808677045242092815079798096606310039664125555053628035621266651291325403778726813042826747134700070572569894263054001241517995520782649071138717617145309721828179549433595926454586292424127044145614771939418647786359406135168689186558681259489591964790614741680994527446889009119871019007828368542376427147170385019993429357312524564516806755757185421982743157504452059385675551655332057103698175040944088286206203696130123186880701833290412822446428647450651378074810674774323703673258878573679283325977461827768317585476744507182068917730288303576662831778793177530039132357236924973524955551232339970844736908746836516827987971140079865592278729085867291324655235438163855649677465383726667000772035809384689646276928853185967889468004988631113894108801394281377846636810920324088611509228896188902270555022085158549743124147963713810574995768731458296911936566178531372788921507931731724745031715770150027922530287889931261388774092914785137655378273129313260053551450369880042684227049906176087356989176915160139749674970413575621867788636150114175422740597171489190223108514776529693426158858682174082187311291064677067618612089000986959739794416199162074270269416375366770193835747230482227444422616666437719898058722264210530691949991555727611277437600630809191691923866651864508901861513676217064127130680686314934413542689072280923638372907323680818064256013057748236040459614287546810112704531185491749867925025968350749033121264961794992808225684650477553174311005899399813732570848586388007084116163473746236182987522350504012687931166052246964091803785456713568664197079192820313846358452780531226884254183931787511869619664245854876213914219534519155928154117884466083297059736307963248878934050272959152694270904819080477083715961718925946167082609487977204521807338048153437719657014844652750391516183480377852818118318260044260545265171343356548594673787932554535903241563409414387171565791723887659301577591672916036187705196806183301559136855366004527116840196826814067907942357014348267717768650056983455216647584336475494327487059104044197825372022968585153482465979245045885796035186037646401764031157801209241011675808193792496941664437438256238703692378312606527902783094522793289859360725322527803796919511337445654411068466131933515990529133572961653928051794324422071400178139182206601476981642435871890850329494532161822604095783131573891308452124793539309584209422087303615927280596851056266766516889439001232744927102470449948036452370603088771214043315123192121497104083888856749035120082674426782309865887614666930532582624581244176618586541309581520931118646267577342608082364660694716684900450167563207316022071484331585973949187418005238463657698028955628796818494098275719612134524939267433024361912966288293755464003199101321004650520156733485298924349125404352099647051221110165953800559525826719616077735190310807597590511446711038532993315641580082583499284800411199509414834693041754799300587929954628629239459748155728145767755514768464545971808702094379624617186485661144339982147740430682588213991005361774848839920018899193288232877702420778131180433363967983872659417816814451879838332560568096285599213331425526404607283804932286550837497565617827614627012116007144320315698013410156588121347621031957534001824577267910431411064196301339360901403252280584088238029467218662189937673175047417256430688361572078231291224416406300490980213673018578039024246371025024822299587139719273345110142926395180015170617763772471556438522021601430488583752100268822354986376911436728238923246751666098296137675799225544580386942923718229650478202944258264475373298693209399364020271196859215294088284613561984215360307069753121280942676661378286479632647326138750660064995281239608060983499284239959746877637430088893238967216136661227276246072792403304518018308659284124296348893500396863338553451814922910703307103030627609250522746583841196100481742755005427416358072564640969029194670036934989923361637676559423381084623067181830519982929590262895452930187130980919541942909671750070669663098458050287571693014527806061019472751214820488861883243497527320890375670984012708953037876873216496825406067273033405789357437678558520008916413496580550135649880677900204018142494198946349341914747012634501686341026828383314339604344058715706728834199046774540988748870126349444693297032320566436733481157240187998637522269242933409399954976659090694090970472265516093052290735276032)
              else
                (838433282411507521317491251389713020732262870341558116832251621430133215261330351072414448047041649277232945348348613914587028192589672318817758263883925890491364984398202404671976714367720481920045740754668727680653094198392058238799285579554258954502672635182657317857203416774187927517463153880501002213976646163232228724874726735872, 590926772508034137856984056596156331362410032536352132563246567220593497854662548540433147486113214825969285320583956765140786497957031280702106047243282899450385796200060554554413181719625839417234787807885923775926553421570128521624296551890238504994350110371530166123634258763039239899761934695332691456683901869149892658194780708503961391915995532762331851862564594502899181550758352666591246565153105611882534866917082636110747193149121921824588978049815465552316406934902713153251570685377190809028102506790006049447679309803030332072392506468090736310010807703697202524649134443033174320457882747616906546259922417121002958482410983934028526315061766236252234081817737035831219141954597006262966332629874580347122630890413000466845336239060255112907159368663699367342685331447669735817924334124893784059797627213640853561661195399036867357672045390521945867217022536185951373394971888864298633873685951930803540667805816282779591407686896859939215469495326284303435344333845158393118111954629252946107887342102206477464675088140198815103316413958343300842934783387189989054384056778154904859831048441901520622659932404143442706324106621256310502625453954175338381185746992560986373137303118587987131192049189765069631171776131813280260043914964479057268764478160914073515858545849430971377889741582303685407880010128749910760714433159846708877226510729023254947625562210497715376400569960464699986768098260446166360445871439701519019451040386566090928374191076991677752170043409089622897730070050157222308181296820574382190545206373461804973065703988290737378517769265209986334845869489058771742923299677485380131925485495809357801100895145063494875443972255405353399032655457877227253835692345315431983640825241413372373733859209273845432590022444903476860791161289594707131971598518944192415246958463057546835130339913497141472989570846194655468420298342133379222708169811149885187792072899161786295972715809687392482609149734470199261623747774344379534735150180926437379449231927647346962608770813442697926206896470358350900154228726982308756201619911010178883766339194832802304665416452598229053651505548415565980864933917972714292690565611474855626567535828272523530429208825006243338319984188945801554796417990601005580443218671758615862664559155017887698018605370738428909787505326015144885011901253334724657770032998294660706680081963023287547255769518133130240874879155778003453003995327334968107720531309142779280184608885704889105657843663698201002053732291783025591180400897050124822173311565978511900803021823133443587009898568670788208197174661944628671423479067434241493728462750260537912725872547446361617082561067688262986095864784261721675101812524481829360507580294136853888776328780220215722873421183753190949189398376238883558326008980452929349105940039847271506296765063061603291572661290758853415607663974217010822669611688524175588252650894052408266414901830246357194233141456609968033805945648429090561800666277663124650175175972737722239611055015762777800165805823014442833616898400411703863915041143050332474164886126147832422236859948558360027239850926582501316987558384445456158226555498795380738155921897358543095192911553787907775285279082220270721961117652769961127587049347845191334678426168697014467717688541212428858111131724408600218273901329190240562689261420496589474550233976947537173851628618103268946807222931029980941261177248333117892880611832487474379485554226945601563404024928872309362177811634973699428712987453291293394775675103605490963948195417642393031733617821219570531356674435902221069016644714774949184172586901066986294276495587935560259500808141801931767986899753314460530250242914041640774281943463833392037603045284127125746602267067832576303241288592384352033345841376732814927214802062748595471290551447179211248664205478224393364110705086556365442523291615321508703284197245270509492470623535485185529332096160163754122664536940003334566102827780068544954665970763260892191250724523852428409862066802263973288455348185010220718387801581157295847841618241150801810561147346886829724214216628099717402340544021589151256534989754925055606880015909983645180784884764266052020841020537581595105865413305467432190103409857242620614836711072568503255832503835372796217647047450869873818295919406960581338309606113321119366019063321052712927123511949717523936775727364909120384392300857503336865586098128712340327664664049700676288914175697909423452156428637952563600633410955577521494853558751230476855806125999068404103875037532230993331355864738180251499113537968294515982756205161011619337279586684327718349130125843284456467478348251088735558618030877913720038818802790569076570083947908632344594003167801022290608590469888900906147799878240572561508401569317229129879624339359469532347401418829914525024088307439836486532982745014688849450907984885002993723253301818452567537747028062438068132491988007218421156324809234028451129684104038480301769626451406458837680966333981521129364414240227844181131261986677918119967606136577425253515345068541235258028392150838543385544226993207634830944548131483933095195566831606058842027762088353423770599865482266555226161985433405091515455623725990134794436087496776873009502287170798024703782961805097323841686495658391364685483181489979192654182647397631022645093074711511175207900553612798855166040255923316820169733506405821808691777695092591979066243684152309870001431848583138187817509570468338974495115772064164135753429678491205449720242886937461061368725832963884053710322567408735765432462655703716659835849375752741043902175645318671538501301346962677067309184072971554829324854394062314671291720296076707784556836277217595810342288433111551220903910987927679545544399215462362902753119215608008878478344454351789865431847981616712169703218812372585137299498838155864247516412667077911998122774923888999962485397807981919585273668582778161398184356223581367355761056958445049726804564220759380686862908871452542859310623089514058608224448034070999439749743233770441681762691901920842373008810930288381316696334995678139296938796178918898674349042290632316920527509509354343546374372636013761050730455894873154817120670509375846461605841709590890383263826577905002786925121253985624711359807944834886058757360467938729691386155864131969618338729438308678222965052395560917272715333493500274858395388659648879596241903030647247253625914494162397484032283054820670794530245437367431552982017048766906916293421153784491474210832952257672173489615697685415417250790617552782108265864483922972267871260722300921038619481502845551381362206723665104986183423770595937866227701781942124718568433210781381820655991250452167495064222260243410047526337999304550982360175136200934979144583992687797253341459165870908323303895798312544073582647869327972035070652094109527109401495220845627487260403954292109745186753738324605517309868271899114709783176751164082421424561096286146697471087655774991273328161047610760209735736422173358258055080393537342069476689736963625603026573389188576364152306996250792117138629837914823506359679827672089913132246052689950661451703842659274176845671337799200420194663822332981925948077522200644046953000287715707993595942117545376072146695779454469606923252982543146837566878688521535624384040461980270266672555833019051286633137081855932184918383495207214608737718183947709100004563328345188493628955236379268774172966669501673858397422478178278158276178712538845062789129739426126789411661809434573867938691969672591154814612704013807507744959037565640007378714511190837451346231354288098519756989837879402910465268221651982183062240122723288836177374273774721119207613341149792298525799662879464644269339285498163002719572237834976675211365821710338017817214844046166778141355381913922681626916445781569408015461278440818930360206671141831710302947943981905139270403757473962700256159916347191416596408899524831541051449396531102549318405413731421044106824066322278884317520813610855960509331065042889392183574528)
      else
        if y<30 then
          if y<28 then
            if y<27 then
              (7382822171998606333874388898587385962334096825404379330067449141015375262306790185643575004041084150784107826795234652107305798527105479678730979960037702107865240070992530163128710274969065740971286189982754086537179284175155793099727492252231938917844480086130733713410669634053868790750408767196248430157566330383945154564337071984391919616917504, 511792848137119321339604105901892385070727904082164922682005746139271276485739930769385525478748715309478671517661698427419652393176937631399044757493910301623315454063497563112206558843800167004844762526836180229850162899171516018399559361575996153470455266614776995417639638984678804729000088391165439764852889674292344590910635453668042612119637527372847454497609013829266320460677066511681303554456334261522791699277081262743726587689510472738533926927593511667954055758546135914454028343632864642794925618011392072193819001761524880962931753774748089935693000907672899701142918813515249830913128550818891433061204465183790642702501619180541915146170388459937837162165517414509287130220037441248769303660207800183193892027623600001772714000105704894202601406018214564560040163467069972687677350511649656886687364767625511399556098646038390170143127337437186944728548013223288305403406915252270126145069111437028712868321474985427875070954307584040143899938052508306910047955941397772628343444090789035140465381827038656852356710784502846829492450894166535615071101348771889424733023267719278693803425593562079712512015386565140522921988057986804481547906904017126054702242287208421459784119768018730868658870172536036224576536748696762153222837542531242069630425374960291600652626066956870273382748226663698462110435686179867254862233651127988326917485748392341598909498397790081383286200157688779699352534012092223261430104771155594020054993845562433377103260377707202327715794768554225971928008623614297430602255078602478477208446650968030815293963017691188880833319085368113149049595173840668100281944855995479922012436634924487361228669514147913065015855826718744735879076946765389673495334598910235774666006134674639444300797018003505798786266345108315321353907848531273740555806903966823113005933423727363039890194259907379357482576448374746968654720738862504678588341610246586446935087993427572275499590455652387234819806728556093043795713301712959315980869731754237775122563655879263156041773520080472704335796034745843046286200484166095889400535988479021132097237210471058120454839494664606853123409269352716561811050313095663433677923544010488212290401793834067568640964051926424677108516429586891047069898781923072447946485024645857147246432680902411678301709442246135750933274398000199473562187056373123446538064292936535788826769996148648677745184109197351912289520747532462480675981826848859549348508557696528961406039581985706151162655684181532617870358640519318984013664670488639909169946790703917792995012087868035878770016568788850140719913862120594720758547041382870634530845302198535581088812462279754132987378825285280905773069306893828383088647253692895011884669514402468746285208215782785805154052289544030799132468883941401614622911469181629200159627731333159017383406396016072757364856755094313504334644619767876510201881291109557268565648570806409249793744847061759578237434857622107153154073834663936445292500686223672094633768210501823269976106377646753215684674636742657390662888961464479368193032017245789516075966305138548882103267743777137993402244726780987891063922584838561902094930152456858309856741687668402729217390918737712410320581321112523077482028874639698903443867898954973772159376558123193021649077165308519300112233159097667266877167895698999570794145892830561662121704491425753153173184456002862751929708884390024751311968083092765072574477483735336338731201803480573777660913925322568081529484040356626077419408971622798479129834490232546432617404651536618004744881891929946388637401070147998244172288487111970213102983284461330273489886309126593553311048407524349819962591857065823089564404111410410620482980496558684100991125971671324938494153901458320941607751177879808706434318522954599265489137858235813021185008454208069590253295268820456478667850257991277115571644224862154174429804623104171114789853787355574760229743151010387700850278406934752376149345379059620235797375133279788023085530786483575308513293254473604027216471232887877030312131101758457925661684641142819976701719556184127826701391796263364409987290540338460909845207987303165595051180890040763136955507765434832690212473162191154954186146151590099442920025558405902435927076122658665997411735379081199966871508125314314737465299416509033099570679727630859651463040774386479102073823129920451733239879544015150335600395816649234343919577133041674054306130798683696331002227258175854976385958879210918916003941259154690092820506938930233488070614025392368989304373051487845809485975474598015463318652079007251668690226809816803217232334816404632682524341311441904767293841535048334007743194175580761474000699949033263155044224941036689506478637910707307452591466439599715030353117547073745589034455466214710005420473959477137418633136863051306544355949670737729090558192565602579712824734308723133929560269788756950007345979572194935924798216557028803718551861811998324833981476078289101598169984678582182667925178474627389987756083449272527350743465788876403627158958160333364889986946547014307775406981511229148831933168623278865193889268784499777813810044618988080045754766229727519668052027110910395347346777067078959234318460077305361170156777245741017535035008480908044884254809523844732543248985965922945094062062437459268796053361232653170427573635738669562425723085194414509026518574988125923657639440931520785856269558537102325052479714539267133811158601461438908141651818686569409849947869649788745497287503911629144567072952112105021192578757456005587579531375516624204004869115122086117708874117622378294118311400766388170478033925227520410171401647359271582485397048291530551459667637967406677890655961306242988935262008730052784659519388857775459099530423698532456182427446193560870285304103344433378202253961424783942228290678220573515831494417558307523700887367312357919970962314802554177045002649469192781605517148992776427054099622329242027367274011010556436447049767320175363522963007703808646472587875704734226493517066664707716280879051357378867770860889734292486075039456960830162993716614697087055340087648148773098597087695211602712715322117324644374530350903467542688273690943398128353432570730702031459776462962954953669796022045915072830673779940606303974038542410322748418698697555624601265250822085802008520343221025765403614591128191462721861345076129025908581685889429134342998715660416192404432791992358549415464059322313908096269914204861617642102525127791167149152637739302123350012117412688162677415682743100116469187198106629762136750704912550941777187235371259727611964444370438014393754037552600529045532787008312540401788837374120876454577732155991156615927783125498501600944502960960197628275366636832256279786243570960387187955218199109321372125474263879425897782188751202908894104877380697277990376831827084602452132638830329165769667684048036649840750394011891684141996670727163526068473326049303193124530736305889567571153475285918751892169166554547201582113775572304992733530093645963839123227500974277624902802551181601089885211961144844157382607181921768860440680831383702690412391682989569841317738486161376263190542886731437812066340341049635761038463704085476080955242099578976239477810302968997473233175032995182147247325317137690445193755279688759399179923320726965678212920408064420067936538600661486273473931751463756058579510910961783420010122128327596474245141079988379062062003651549208617239391835415297876739333279744613496100233123881757000140545040133225401465207294163777657654119207864627514775750120359369723930314508108848831943366863267787123016658583015866498518383631739914133988219247097279678341705636679780228482234753569790982572531530395350253140840613732833372183846254589457129793021524589247692599096340592921504783273598125909011332157941430024616527577350785576883546585034114379361487580229468225023925813248)
            else
              (64937884626584160700666972234175771819306486052681953870590488270679450618870812012950771070255578607015586396286859962777627109894678497122776762652246771769192421547414928949888150043917572593160471102940670117381082027861960579857288626947770749201292605469035959845586789246069342437443549884509243956172373810552804324033892105596729353446059109413557895168, 632351182903103765218888422488227096425161636021217685142917013549404291262573217987754021913385204665771644373041201331013059514364759334122303793745382085872906273924225177911821175944241776934263288892538587673711626239069569123042081229883201218969239273997663288025201099378240237218075152475061028895113908536384775772453807792857930688930156122193944924028076176066372506919194816143493302415630779706954087674424853198540077712418905843274758912649143790354305470409119836141280154939976120081308763868365896176490746456667338607885468943287415163961505180331892047399705383853603773650338122843800647311267804430621453553732027183517366786988701580828519591410617452200003854643091143243070930027263264497642638745078360857796596201995739985471967976887804569678253398825744841396224051284033808984420405244757084181238490698274192533545487593187444942557109747026791099294081104670428554971569927182455822919241836600188640435143345196901118042206460539799456945299481784268055965665280419529198579560991653272456740181203049853605417560795654792952427211109793005195438126526012640124922230429695604240560831145565895096121818000825953508137338398627237680028835644049019082861485829516420330706646835690388195011404044119625235857801675059955083628159418550736661044700588023519839675519430561778647055956474876920045499797171566843260719188196223431128452249500962071658687135952029973622849983282855929161127207476850843379278024978531199536973148434304607311038548026561204650545026151788811439910221336383361133172608043105835376390716582613662387674739933501492993131758273810771405265014932563901550971867103608990059503643728378900207703628047097179574018206416662605867111387814511563581193572701118560288272601271864265588853514298074558758781367875347452512356400437306176105714589360645171951709384093691509054823458078177217937943970910866917179299152360802224210030766695804529941969323782233307584001104384321508730556987967796108003717677956660916339928466152786598738625498907344196173271529588215286222651682594858964329716910557370565433518597592110646741195074302479084356449724129437656268369373172445722304411172022225581220165200711473029857954213406331985424807857210159013285766776671054772547626642473150920525117422973994506911037989663985004482909305433534745525782753148192787179567671753254373665399019668886684158201399196010538838581908199654773285615956281561102365500529492596095735669820397940668773864769033671809433294465383247241510761917156412855721876378239842277953556687968341995294444224760690196913332597539339515680241382035706273064984048188084131496071647751354473604091795232037991347800779875513825910113765404907683460358600376737683624026045393870480156152607092579807034587383447228518130397332578695964158400222186758498102397625282533415818153581900497094602943103480104560256816881913956822126831108151749488394904787401166291802796623375323462709402975764016677572255629556187156597432063944476584483500754687327921738797556478205481480120674064224249378112811013442170310098726204365661386672732701665612145777457880199058006378556104486614351063060316677472853996021545644012239196513884221030413078419622311138846066932580030081161110133179254839704973678134841708266490664422123600965132920768118165227394987538099334888791388299581922990275073425846675141094954538778672286013479338991742560993227320873796221230444726765843309423052572392096490009575918194209261095959447755691308303816312349779845747306387083567320207160467366743175759706948200898514697699233339074202622630178988997290914567328386779062207815986811734691889158751504658442106634282612199198643211273573265901386269727574106999125512869079800383746494096387678569288568920612280311217871012575079379796292349578139320635704586275766216799727840469372223738685883133513921757420431342238251236744558167171878916488074331715100464370231363686620881446719192539374191833587425798825685136727936739326414060172083561447183992529672530014471569505921198215928388303007368756365405857052204983939423661089218906541892976298689060396480378109023550930898549849128466080163269104646614766548028840492427513997667721608467003819074352954422965753847926215490100700065539181066105258798259413237329813985152871936756006130876071555553884068394953580736545480440561856024473688779689353213520833177597355051586825624097103282025194947161102577749101326169376142324593612940065508894112918393853815895759524908230901436797623179104738310792361971109750704380166625561625079236519691808571022703840147059075737281159005618212542191075864975891168568559287785442268974858525692514144268016496833983975123697919423177892915037571429002143207117313141358054441631538766712134216081637733735316047449245582640978884626915331537866946743748282564592986557946038019813067871504419215483690627836287722869425428718011315504470189623046524358632409681088692316301959252231873603238153479848794060511898286412460358964067716156946270704677733879286614975130887643311799656926467237475626948798271010814740570500312959895814542811009169586656447335199874777765307891324728752768945309901114331169971740342068995553636163285441435016165341814554474986480632031388276749099190802768384072385084010953020956121771522337429208177055740887354188221139749248715353439158959657729904295639733767171884443671947769470072152411738052865355745418478788753066561511608294863545449497716939653094583605727937280295115115088815565644703895071778134401783048880402096185580419962993290319824413444507113283066587824149158564419080504998795147651772533877430880089840845704944744593277817172851199202262523227624866310428896098761891229358960919417039773445872142955100017913103856602928890172566049230533403863320060366634120063322828675063655516089502469394949693002937339674735689125370964951697294057896122001180439989943705115843009309193931837529510715366889763240224363891039029675797110588773768879793530899244101589670096833787010412896139438868619417545543521848543173442512829202002660512892342396411123362099867995516714328533050064987674156892142425490117011822698380460588565126708666382371994462332716532083460838498675410457832745082596953702626693848982276016325572597924125889938944421157325624001197107566869763485465410319141829677588081297435686190304251648650102111201545348633861416028931239900828304190994229871196288549673126043471770351994366449967835610838202207900360279110653668014268698390602596841861920583098746223851729656780596909806304541226311702320435469113335981376762302647709106350966462879834886100917077721321515817969758488922216788980755491186015129712741649121293449573895588806477055097636189422099559493074446000003283734300486091132062739845202655562299872371926298850757237998096329741547126378167355014764295184162410225232748925874160468761248470348356663975118546655857943241761702460035049620561898014457618809108168810986193523513853358109610526436499538358572843191215969606245136603057349635018767010306543758888783093975232366211453082609562426514647970111087146785325710982738195261983405182855217064614936401885547927182650805235791670826844651191742005600458094724343973630604020993184016539166336928632567168154248776818887685524553817254811901246095243257682303678303656107183367539190757851569660201014992233922865844909733681717362538269943521830599495582722670010175820709462725922640908669261973660595597980222024329954173407181136541079173598699921753622925220733769698501680664000287576136921334215090498111203422821810364911477767219568399000178642717433648298954185938627156784792409524945688391066660326853360238244064292566352775825341903356254489233927449101512321336057287597770857014919970719635745345618807116207732578206344719772312323515893449605086905823697890069116916934477853899343439443033779525149319575760523520848350359114664608292566812064394557228318720)
          else
            if y<29 then
              (685401294665619117317600322244423765339509741792399655492724580573693847677566037773960484400476091819765186445641705560810044564018555241437755582359426881355894505339120749645294375168345814108444465636856087669043085410345817341487821718504458623334010548798928097750466656953361441551603313458149371596787207647099300755616246321125415164449733263896332157527310372569088, 66018296843404537212790696384242424827440017155695531429662303843791926214442751426334646947297150190815253209679403670153164057887363251050233967682526676120729233334241487941113401391493587271178313108367129863667480928153667905011004460093345488005671921021661065318501890211808937209529656577227190782295867904926682318787569707242894003549163533897132631051444102542677349281277894886194206135687849792039790441556011067893899179527575851055026551151381607007622042996967007818280743683990115995083843899391059219388743768029674716288189202679932921010488829480741005826444412887897203562834520926909297913311517917079534044650831454109634055491273309464698624207911754063206115643771967200259118810793284605608470609285712124449702972000711651391014591147158324792614552281625733923616406855091266443589240816491449391084116542977461378699634403924486854238498880213615768380585537630161245185078640705132931983358433327539904480879592590207760221219858439777129057929674488050751764298441241359016290222229414284935628558724720991034380363467128608600295728519211151566691880838045728107428177612434346210974463735007673034812436601892240470018033990624677601593281673315029781308654701488772375230020390719801663164466703209053299118460142189784114497567841239158564078493436891275794515224640511396259534445068333845627235295060914538446252406209653908269403102346547052004723793336972540383781641240438666111027782070172916294595714653406842302830080827696811801553202183018553436831497627614037348395727397513327077320466261934659580619549295136240138597869973841951766924077414480167904375575514721305466193038018106309224405708223244358559189762507287613036595338252611432190614135279954233694904143127894506772126694628330688299998850219357270592635905777641514528175952741638219611350069407989613009387430692157562274376778358089512611658987574016584461065764027502723100353329357220848938224739441223378325981093578089690733261685058326468969210513021553975791495660153298937189699112873160193547572252816281061149708380434686744184894765978656812060245186175140894220401681819949548333425215706388519325736436895017684669012286985922747993027648415811846096301704789892364993013893422315491750712391100749415824225370704740200007613126271557788435824744248405985386398800357554749370314689924245048322286118968097808033628046824088161951816892250159858392905222337331222924888030019550011708103757132289151385522297646227183371340303665245252105947758905851409468840962649506369883394121696523214173007245990810542628430325619685920072772437201573958393975225240579553356721246493136906049147734954111784193558071367409721946278628024858200667230022742530890317896111132098031876676060842857631222549147955586115361932407286428255063359304450319273925915633478361137932029882928928098115025886134815698821055394069039883718688454774349266198523162650121613841806635132814865127925530904538994129412511653084556064073758807999090466357742327133701613190910275438503539420033287841448766242160692710310884925323775919177339160230535896019457830847726664712787388868410456845868950504000014424838573850584931675944584346376719126997168844088315025664931366155556321621837751000601948300824186433152320302145770352120476632831109522409390225858062090581707152334850131690496980682291175887595045852607819986793747453008905543461009073098232456791971727012697901347712990652406936721926147100004737575699899130941388318252332943674172083465488199933781940589199602201888203766694408026602401389159684943247143477677170565672427687396276161275534760354679398396802377612543663880537927284567035455907076618375841557270703064010252103344021924995446968152858538383441537824149773109580443509893934177820167165603010899711609988940763654609673904854388120535442688233429358188030979125999579095029588233372706986113380026210648110464245050297295228407972611195826714096992014119212807611375737526093627259754447597154218380126570500574010240499438959156532820556287570207181771339184136194712181639988367715251194982364217023704423286009909649369138165098762130976963855760132852808340299559832858355897737368798845396260853700429799126033009050878101847637813162818785747328235479822099948208714917842445010358353447258119110301122951481362827573496261205805175014609850354852926954780245239392929715649285813827047662814977311897490702424878275122356702226338482267808504227142320067468596899389477366800576993872557302130383507188357545949332289322002939896527201095605607849320709457005466665759274474636244524816708438009822585629142087002342014471542164388109696310581663106740567346800560911165343982971760004849633118390287611706366066847124201291268336866702640568209101870705910114252945721546023770481681168086905662832170464905968317200086862400866614090223889652444301008664703546402981129275535418627407856137881036118848515390601125758196489574784982162548089099650842919465717462982040602835321854217727868381027132396241525035823827633805508582049587681793074757175387108354777537507029182861135996594592598407966990270476602676817401196078817984597579448542468158609131919531162397675215923744844963851839062074102722488890406993098629389393056849777361263606150131608139788774963974409265952772333189011263975116582939133521306568425934055082530875444831929008013305278311408793986860487467947755982896584554511059191622849159768329857048827803717163989509174104906719589843235232466233656461671861757179276711071151609719506040887359170857848499399434485319263664703489652146563115365407805557335848986928797350689579726706697789904431890711764778362087162213877174529886467623800982398185528059560047505197933355100962810230706454345974631094617852295073251069012698699103826873925275271085542496195714089263229642513560513080063483998059746282468509084047287489455564673725201203518972253797424981655402269425448751861770574936574583416179006333887135431443078235425061760196946349282670575312231273664839544995239523825095845135952031910584260809108246619327980894741858411901580902089943726160497732395982271208662078992934966727325971261204847321714050307172293321335188835480590845817317009768114745044996737926628333194787854372821372365543467414871857704130713087305526069478082925756647169796110327882648229996565734091620532750270532749167039995909377289917955503304360324646734936620631102164003744717623344126990960543160499490825272394167410676193918219754399499081673666576052206537143396997494810718622658555844758311764701721938040493419424363609612951069702929411358368133934014651506570960786319780340993198282183866461830723308853368725546594286427734640487882928277778070000206715461079346497462679319691443938446634956890539505805801237839288517941332839742844311930381647122162946051270478014966675407379976489733507140833180289286417845800629998047518048878190974826116773501602098571743572011618265755693817165443493826453136201098224924555842089512197407245025655977520796799563565364841131426771586383473646231193212832894786141720651236264897134575694787986345785173183075994578013794464253132227153308508981891375012638386713117678890414032433010919267376594566412395380576823741175468744444948742237444368444999764446179563562760872185309631090382278147960172061284821411022960022652408383304480173355599754320353572712092677141714536738924235051696108166836084955974370286050491944088917311468904929452502951572534917459054704280206728582855078265897803491593950762221661334812016200541107085258214329807631143623624628279216849408454012849910747107945970006804889217648510423691701093795230451896327439372066162491906433160089266290384249162343236149749471464851101125719742262904683282600386004645402679206695152699941553460354294402901096508700813255533013243741802662957486905332482348941312)
            else
              (6367111659398752474442737545909444442892634944945468241897470218300432904358808167671343882738187854148745669955414944208018294696355903004617987700686816803898529234427886022065194540033602775394240213412888961173790966455049553622670277691902286535904618698476597539989172362873767975008204919825937236651798748578501714259777476719704713351847134875050762131389976800108277764235853824, 45653677095351483523710127778061416812083282473547995434894497832931024482683529721108924537209098676199825904186698263969851883118127879185992276888536200893464794511485697066965470284900743497516804317403285922556389875110187623399070130557009793915843542387138015335081903525199655708963170277899810501256525225520029858332330774895143594086323359986534976162320587438481347244952840679324106128300812938019416201172602184690053221855476313636881920140872805093530945139955859559109443329339908877743236552165350984977995250650741278817722464815359807998574699240995445780525854094031276382607030528221365924105356693731486542827510237514282698932698949409949285965573254984305242587149857796269248680267167632469271251795223179644210611812761300532165603865578348190596642351029770600585079601488779200830961970466720649360126443886375264036623927284336611750214355701383303314988739990233691780822774347512202198907711934665655412195228295341873021744947416306140228185704085259070136647611336553132806607476836183951683235178266534569739254377939253705198705960709321114894262922289184372138095936965120909897628043871799032879642032957377762610416855026188921972441988161453713116781684466919607927919734830958749487916796758393044618459685093019058493221925878239692478363178741169874305079405940593909580248277862789588682988740368817347891513782332060309415608182897218515298943119955606327820229760474989003520902798923599241338960738879743790228892747512735297544905970348934135758772589321121966640812666328290538053676221601380202462116525291526043055400782746741047413460943689104208553176964257580824051935622812112138400704110517296211697124499432400907432150813043761609378533586147716152579036544137897901219036483992639340465123695794054011869695934995678542283214333416837137611171348725948108004472477072042274606167552011420886969580800161257426023470072728462046510070753047669246377541484878250102753596475213522508913456734891775670218112168511325537315049499056073016630914352362322726421858595704579668214924911417108516700932369696333644381073632677420987678226204263521242067826533587132064699499785893475333764953914449012566148603590610722715185967708451584835060803200709601874182906282258408385813740011699236742706882905107929167395134050573983081675592000027629299671521732275036779673398786695003044937471817200159434998331911802598425381241805502927474441827197372584739317063597255082661861497782519117825386742722070751885531998207224450461506715822295610177086720513826887094045665933921394455978812310346669430918886374768056104691085314317424016337044941822846859921931221781207716601153662524089923221996117096886924711360312206160854530428360670700140972554140336300423665825048194929300151382812932699737139432123670819541491421752018229322136109327938434657527431437829681521549121269584204887418379101808967264642193783597113962738702225468515956698754768277183353736643039577325645450678781328918722898101309349006621189354185883397205566476184865437857791238399840497528240151569401205937994752192092812852913389077493884068829795144481341112596921646206248955701771899081693263336068392495891175601380173102149315754262462345848977011987480438588152420983713718655902809357914550811742278129209007545818570125971971335971341547578413909230872149339125920095784763611447746356987988420604200433775378455160608360550808758805605359150976723762368032846091707165659925990438448537624010032491816473757218571187935692888003481798612575691768591352237580909236354441305081648448011783593772669679731641565433970059829643033040863080854236005962182090075818825075592459229396931670593765243931160366198257793458911470689514563056294717484512051998815272634253599317348901322847399390393052422973382876031031123501065774580239050762951667912787491148342328141527396978951975811060994417368348717332697723489837565466565481064423095865846756031251201987918471354961888010765852478396660429830149374676943568257928719602079009008723729559954446789904986312556360748465620003332756480979732024559426475786890296378228638833429385130692240093314889816425503448149425176962256082740830735695433363946691505479112274480057273832163356166675870862679234201117138023744677259997889895555120109425870664408790537870425824139656738768555869799793416407632669326182671392901235791542849983281095145584690000333433600669732237129009592377457997943680179950253055465152256462432473479311212195207437507847406317544718274631316598210294868326270459610749166500343573276987032506369634488578608838942665675146156267317747833188803509202272765917470368794678937457686034169647853582574903003180959740714040200466383671100455694776484709026616597335096643851942018164767323469920436702672559720691810095876059824963496268541742891414389451340703071147786358210287093253949647007025210820312787282363212448437243594661762905172187297244586868964656450444903798516235691994411367584622067613841541622183800434622699231637614761222854996760865147274595059901494183989609889788229621104321763249507453695068422877467081399341967153497514496699993256202569029327303126955048957009445577353406802900473948166119333196763661163017613663257990026753819164975055770016151805050721171443812624260752984034302380659580117609691611111929854003511280031273985592255292908166454930680815425715173788728332099035193090507294729007148379877451082476470360331072623116026598676240725901892651304857208379630519329179307136920770889886614933350349850647700071427328762440770709783450412719478492496593750951650813526093854459405044254756122597755496136281861855811487161341623074228049996260139233805749868861258521081153965956161694407705522043452861282688480382129296631152164761410473087777461064054836692318712820219693570826815686408358173546645356814744727595727170753111390685505293642577988365192593875666259568140760920961951765734877302045069755580926154470800456420054476249904062663755586440914311279603034373708520359910912914883077508609398273671996377243840080115379100961577604428006983341684759005080232828178307309056426375521486307722405895017609762850415852893432588838412968575875783050458713085294010208105381969466396175677992401678329690081368830061199526087408890399326627992237028996294295357547033869277353118531804374191121508867472911199944264707317032581655167968389279705990059791660412142416606459632049966053252668066660758324292785545039459969716044697121238757231777407682670762261445593742421985309618043350518365826136636778320931368438016850529272440336540687547901171212311284977938205233572815383438707682961291963859817817319637664443987889964542596309330709815875661896583699629521370149109075622831217311856718392325755722066342484549286479104534765524186995217201782643853920148716134674114707582515219774868595808315395571060833374407398720311860085855937395517828303462097135363707769378488332979869388846700553212748244602742922645100630741897670788181258844853818077079819401994510383869790484814130016920122924208411727685554213204048041128736076148222796544016532600122312994742889552918958084264604977315936153480726766161510090096753100313085909069237969649043734396911393560028863981933956709967267209310637658339944340949920178109379352580119030148533437782722373467397529292866140641204788714726998133679201055100008224681345288679416496827688046243397016889169360734605365092331520948282427277479233274252806004013207291967082529864697962176884916747028629447092490928539619677131478377801386224950425248053876066571698680095101080443312597742748616255503592625105132765364110409823147483971298758943063038719802848602021656682869220612958880671495857190392024745318005639982512152333244863984035284822360694068142945060552511829311136443507957351848008075201193854946928230400)
        else
          if y<32 then
            if y<31 then
              (61910634334805774999511331754513303648793841921380106704186924954930828693190934380783174718806327356735795851579273906938836536309545077303836956465623559095927130093891970959142583969850874982102524344270975316048821758777298410952000448394516043147826454216869053543375988537416488728728939648331485667595168594171326499853111023375371447360614846225556272012893773271862110642717346078363007975424, 284217279913961998102535788306106505570203980326106159432968167851528299434338809667552520841413889126571044579801977725679798646525215015552858549984070683162654836919119135800852209014657460417231823833491867119647365893252364982652757044573608011681791568251262603865783607538161059261413737858845746916757156445058105263159260872640207743204746432033821344220663308172892769455234624778438767893159894752253488824997725598500127073284104017148131428227934751576610009378189919849413378844395583540310410680988902479302752316584263108995058187813384505238270579568188511358386059930044258076385100572406579753879128234000292608639974399997645986255861442369278247291433284481971802993902440704129123465510313460662298701227727377759893514215299736583496269152549921274189524680739590587304166748217618545947009000085278574021248878182647523004780742443413974020445972879188930196712683297166633392802213412319454347423136007804112117183410577603961168262090947150312851442927736591373091355852192625731988447407213577215232603595594142866075621003460308266802822313270325169054270728172311434552356479037862013341123133338176600264218582990385045407627245583891752463321110006431016244631010752143334011471530332527043189765155154521590470874470826322150732851203056650420239749379439642547783696791602759179091766329081867966228343230443436788532398238079011266765688027975813005268959728037496971222959607079283097870727651317548746024857258541747363817882483833529909351665409162937870588137921697787652708529656811044905779607315440025044074296043149944262529935075564751223835997541390977991249630845656146554378699602976562694428236747515126195694403660949314620063692091935537308470746293737480201975327571513333277838488245319730917941065139422751548028816581904914231075586452066552498137395699754429682199001129777314715847460048397623689704454309667697733244603209704110528675678422613283319687779421797991711459403235776238650308485190543010310932505730103770269599986361051546476792146802458094681884451639904589848401866331053118100763445343450727974469240285819732231441188717718681790805250517890433937398769056868585022942117243061174356915249821175376398154650011072533119959324163917454924258491024335524512316473476607714692964166532587563718041108945766729106274180832403111204719864588910072946888027257759326393675257030617659839852378121514146067583042665370155194653627171651280828469330948505866648305505692546475055131126019568867441411366937085620262377562610435680854011071499262634274915897757927435780265764870269196801800115255575426212802627268505020972015438327221985281065559793215911009911345415298602613007394761567364828799227145637944695841196004311559447936333560745114833767098574378885901313016579065992690184205768527795436921919909096275852684952864898759080967859251146498018825039298554534142311578486376479611901053943002224937221892397105616505783725827329857206722039801374988129155113291470117628431398918924479128022552395319649279551758837857877057388505086426569353269183463953085396931249853371687376952173324536508016407843055423862190407236365348143725006344406407895307968544285929412382905936013926290245760484828453484071783511778230575613275857264172509025098002706057826838077477224815111495914141723557728005181668075819157838723182383795291885264097237411890259434124055022173448371345927119460559211226814529811917613384279365621558736487776264216633142764940125016147981493688362657547195574378224975226050700612884112284326572368246934492392090319898929598104212124054799971122542151955458784236033311024655130079759003254813291447432108064645159356618914632284941748824935263599630388144324888328644141189546921113818482430856552341686285594478712572645544887634063568022931940975409789642327813445531193110234864208124097659978100151376906227623821158558180699555985471137671947909776281610119894945103913360141049525101890443749627835936479958564689065784473601711060287964749841614228819684021751955660627875712713184474709410349749553539777497161818967182750370637521956711957599255615085020789508376163229633171408635351198355371590539247130224617507750329029156111185966796081132707078970388218991983317432346202169326489012152021812443044320470038280319420179407366925116781886394422658010911339951215253030164536069231029858829355584453385909471337250081785909697670950270613452770198226621408144009487386654427098493341417412468252478758456652599116014835425291421051154738711595061764248973761540428464715490150191286715040076487741082538139649552813606957369728439015775127773357156260492811054994340191502399708693958951017418184846721092812794412619654804134907207555960407336557476640371905724146581929450945475196941986713006384994276111898818415665679602624137413058787778741604926409080678695097840428913066562696622756907340749887810167079165951699329520241378505898717045651634417470363797206756564960318469439035747420300741630154297694030088808126357502553078527792197829979879547250805899335347369437727920068889902718227634951593299023618829164644943590057163906515982877631975203506830043958653031328892320324873919673599318674396143399397681342400939696731052846565608911896934498544319793279009968542139576621841327000260943257109574884530730130380394475517280847827401400149215097371315514194506274851637122874014710979175317240075664874547132083556701793436770802403849747954518980029881585079605389096035562876773861768042184623655588380403407288328817316151800146788258490936797657908983184002786017643992825294463529760263199275130729359239434750518589604835864579546475508850863715676737582610261548094905966921502435519934538667250754245258189464879093566942980060332982374355639628931580592257442195524395969726842646903685219912478915040133116506093666893787838346241284251649402147593747641937307828297311558529976300233286776490442352044453903241777491592091935568219277512347908164427463524672495604033896328052468189287271129081924337739253166390664791807915107193145100961627592524261425665267729202338575966624223238286517493711959350607675357369393068790888477657373881710696451137034986870515456433852957608233002647459776173342474143485270156098730169596442847771937094580726456535109297413413076995504603118175825641285917867347590184908604899374056658953924079174027149358713225688698268583369662485847593104751042998234489744144020386517328937774238128348677187148075625058663918747118740290180411256833413031815297117065764853849766177168668888186887534300716165184003136749592746054592517521427201265296325899755411122613271482305842830205117608439694979562371397058069868856336401662167050745778947317673404981609327848565228839952175040357602394549004285386519976725612174779410924177427131738453356823727518215230593000371370436847418353418401793977263537345417686073484118650241629684947217105431446046992496149297227595887522396486406573252708626540406087402039162743431056136825900163858070233275531189644294995285040353365214777933450613870678667972919662647501412825289012610045320207108270752893283933139113294439827638634826391581268255128009520927263840199509483743670018818657549340975337138238127261776565604519778654389772050258362511898381372502215349512163324722253684134399038416580512688280368494051615678581499711210226805586044144382218067948690474473987269667627590196553688519654502666817532637756355964263475019453881479595702180692519753577302590147397355377815702431430575867166324731584899881925712827129329091003467391862618753350568879363341858433747596143285760132630584894370645632610990369438641577665211762323953710538147440414952006917434286812023713935133021614473795017091384983869880364675665440476331863663517833563774718695105519171742997265547059117241960473298544995784982528)
            else
              (622280662759882180174490329432940791364525339300785940738050548265022739765081291113443049868609973463782858623557187737353249371170377080015885939830225025332992471098793969762777799661441397505964847825307636158178282349967024440648017043912836500322439773363264449772463556101037256961121436323131577565460383864375016511293365535505169920627486875644751542309587383612830011270552291506827114401564219108229120, 10871339427107820803922535105950220037856594825879003323535641216233513915704064013289036782450516476242409311818723002651072590047440611090465087284015047363002968710794757363045694045152080184831096696200365624393550273548332402956229216108771896894190554616887434620425487778297170559794022028355323000286665982947507082185856558973968828748431803927987466277604470167408419492783273338534521805013809043021922055346612470516652301430718631728965088088982099341953792962898594393166800731731390291457715722810152674810399394705354222812427359118553956550916363998443529806647362543955426386666501591220112101041243875402904066970624252036098276792934479811372397506808816897047792280485086467125009290239892862142275242711385044661245999200598451068612019889216728542733166299004676899842155821072957738427612231433891548562836664835435319629048078755642773136281260904082150510682023112429148958889614582859758898164529645276700176451001914176850395985696833990587357537478300044778198341398462529640359429971934862115514468922214977542589920370679489416121294238758590168537635771620378265558072189140028468298888244371764413162877837953919662771644504359112597434857298225371499991217400364167721681886280495280814365566674545028084239309174997586019092316521862054299153800986750824457609489552328788505291346706514381876647234572957003055613111263066971910506896210062861577605152152769686378326531764329889132758551132445664564854981656446390951375347772177005082913235268541701824112185587172491184953730669708805430824875676821418181773595933481148833212907549823185178249138793177953577871815063688683439794886837238239452289985602977503566676197802801583250331867914406160185346971272361047277176824966307356788824903589327839570383453564334152301660503389692879791469419971865644609999816240426075556963928274980047226081052186018118105090668715242984284760173331343286229955100685585824708949124545085093466793757203663656299723887621096674081737866537886541602722996725653695440885225329947551970537429630873408066638203895879216938734524878801702632189216903268730321782790828988260776388911224379608386948188055288872357562727900497940779503669934643108899680752702248812148478595726079879936805677158921111818341018829580743979721427324347627410658477471587380442669572530739982838498573759005396941465873957040578857293412714614856753682292571527070465156877607606599330893684956179521864884556751427705247772566730657142150647829517666444370410529272696082164926398380236419334602361714344130400032365703216509383565166221476247774184574025124951526808265816788241895449432445319336322951119620775568122728238443085084791512108500534218841659252420647727256001581127621057804440213676574423099697750527412992449870012572797816278482748946614076195244144512231470025473661765492700444492276246933472015817398243782891260739786826656892562490071855108699972392861831377009362341101894806773250442933157019038904532570590040698808851041069078523717429686047782823720735755035218067788525013734211378606091860652440941985134362177466946871738930663341251576182152679592114761390242749906627911786113802374923238031222103611125941975728691589128515849676880068378250695499705174513036708246201826303990477696423636038878655467682847644936953932748630580961128255022393618878116003219903467358521707719600955952001779152886014188837165045993749151050519589921586194752560432482154592305696209347770325955265806756380603043275859362542599647597122418720395360601257390816378820770359102511842835154615144269833702747305958788848362707761608486229709803732760236438838160971170836018062450011566709352349410213040606852473111409018472233720318133052948163447009731750346178791564127966717729818452120215220287077925953892879097585200227142451113761759723464311504628977695176007235269020522654801618094545292562976358716984798105334583460122798781486102421704147441528737915531372948300974050006076712985253325791005817183769008563108741036988560714396424898372481318788275594427953976830815060582762084568337612098548527135850518694399584890550333489642788572673700233813398472475071573384698228143977480304479441058390511275159915110362974153776638213451223302821351714352308726806758392409528405707754951644116762467387961053413138574918729320568418245816200104518721622398764791842591415716921410363018139758497748025795438731317214056202196165222190391745714208744007089206547174468982396036385650470281600126290119921059338481015677250715368848463912248727538875692317629029301882611241048558276857241061738353223346100731166562041854885176744010322885035118597143280852313723097129061056610353277408875187165043348980734998290184853962507314173075565087885893684468626091022902177472067578866088157266132199420663945174109371672998920248568635870533060988427348156172947140252166734694209630167930762626506558814526556851915251282965789896918484122302081289957063908433282838505886285585704661588534871049910281126476984022123208167699593495817588323994093811147980506629851707387897971759005418338267679800887814349521747881036498680740452910623264296157965854602223251157396160682417047625393219807814236593208617754696501532690422032044691821069155599184605045912635283419269395814782331274745502091867964511236600479087724204580838444952851988364492680290645532636297958628465234439554670163391582655017099391175162723362342162175444744272174526543122112129158725899836220834020587140618606740096393947008326265655696141590235464896002493093609349679192593597462699158793105153342758389726771906980988120435951901179094278649767679624417159659124961990895541151027005096163875288402228660928891889106697197908723519458859375844416534919772485748640360475572988945196318649778217284681556270214799440556474144602945498537701032927485150911804105022667825405463977585808113146292697668973682982496275939430489266109011850228039025501566114070649461655809956045059992421153688040056425700343270451570720820749814173150169943675257226066287272986411338242324180683113358237611955983118168867363818169714617238884811175525952047708032335617575184728715121259974444947715334923751961060758580951989926265300236245230962691711976432725730448856570131043136279409127976604022478664271763358538635498537735380381905436323891068064269796463800228416210810928171643349614375827294622859677169563460204491857762232405074999513521632566607483528873968276859543642771498365465048383764682934810292017349770305025083763664026675618886305253225220428364995474969582964924532381348915358904720333631029271392619182567033031750037763314393855218359220373596030228793417084673337980357552771024992579258685362368722749657907276504797784495474786885806794407310772639391315789852683395114499951069526059200121723071389985601995806286088917425700468306611055116955719297121155068910607538565838052522273426948214570753707459147229614009296543906807157676108791764802243347208782991359358973186628445639605124260568974701825830128491774298897299408703645918308738929758952065924498812504330306033783297736586455530684383132099786892912133782005276875368449342922883805054168174333945164018935369998418026454913877136566160916819623564275155471599374427418178858909737798386642791220457632548447337894114649778646917908962351389270168279647058871161170326274979827229675459257622254457610581975061707497311345761952751433486234230908480861614709014444232191401119831490404543456423671114951282936628273175067593956424285381203334432146417360677141445390853266069917441187729005851025916628768100915781753586778268843293079857605176708257074872895526228834310529987981757011259951856545773387776)
          else
            if y<33 then
              (5930621370741647575060085365695298714921845450059376489985791284623067121647537771501967823789787955937272783650499642631003025038091758567158171359369526894601685076172219076911460653303846539080076985870019839539920822411412125727362411974372020927472122475284880624830041762553235677068823339104859051057505110166863107994017298193883405507207554130495251756154828141631506083605955442391956923518538160707846404254178344960, 3495527572721405906958564277159262541140660114359204589407790279553178053307894417197799391121471572528870884491306760004294439849076552943388665592653907243608152859550173670090346339538224336880563365096010355717670911034158937433434776114349773880866636527030383814038329560531737617810748381408102916926606097009037536037187212193386753609262611187180865429837179438448006628765549752028436501257650184114391797269217041108743193264618094894044343308348529887778448000899381085442742146769975635080816673530596601243477672418183610958141722814092059040602448701046577658576694562509217255463476538915792332207876573007312238898645978749937562706478894656023043433447512038151448140595446728668242083997270487138943344861600643390923507895843511886813795466934459909212598509439910758061490059012870453745939242370945017752796884424187263729900803229249343310997565704585743172230230730404957611086992601173046379555828816956892662176495245325047038040667182533117565773312787999589289465259776267674717275771210260594450135358907803787248898685803807416925642814150307027076765388341140251584424051930773146583228197048965544345357946999404658625654480012767564341129516524182942727886099872643856696837110324439857456514151870116502108374220738766914988259189666753060632924868065081556917575068687646345517711519921356188872277380720223766642987334816459895581395337684706493219429085661421964478481994788556066394017923450808823893033858562881728706746241767712847328023448700141555942096649574232011378871729833788446471353981192603828698947515001063866650988617145457681063613442177977960192889345673364882048178525271174148936070388105519789202836898548055995106544648259176378529701000362318892012945647554069122273334599445426587621770900199739569110121342609306854909785211391651613719742309921433066145141016431998202770068432210270580252543757458902024353232198491727440785810528202942587472449475498504757660240411756308735766634455334304075033430379221787789057132948338748014451540043695948848290687325404562179233304182348048579625796670459395499093761856345869879138161449508910601350889390380982466743586757815640150028931580089219901611057055650063242498983793635450064166479322940160895211788542388320272579043629097949720218427891125052447560608163662740856928129886888049786322925193040328783957946535651405252405392212155042422390007357596663936631813506039434739433344663051043894690212536720786465926978969181857583863216224103122512343774398683701366679430318619227414970556676618552263489855156787850836792834874744989976811538011371766036929395734100002880777372917322450781431044346939102524584226279247136328708640461931814087934299928495673965087632459192536103916143871709522874288370151996159733279789230463038294089757931017318808902117223778299194041799219565909170284347059429745975534745178475645045008215138719439251180204606050290587820090674112262788330076797420824318558533160419806377676984732283929001221081442114520212957053391056870173478606138689660544631935700615281194334885106784772881073189349907638179767619138847588138430405430220182841172943284823743397195413326469949810665482683266937269848983561631338299703404816868297330688210878413620401083448271568913465499217888128107744080987145670355398509624252420554076208202851193579874803481669718425284099399930140406501745359951678346696541082119279663375556903778157564117261501369649262061673444134854176469333600918597017989576938103854394321901300964368254287086953731501605531472849924671677792900000701228100669618021011286536644724352894822493689780036339133643979134018677706709564558158459550352757439280555511761730084985350046988405068611477314100157962332366514380702416687302623934191892221305749555145807366338426147401759521135006800463786786107390914939361886874789665706565160221546346895000204150806024437194353533137812415010085920909047828944918291947733584683770776608562742853605447591270382715458914703064091916912112474775826192538972293415344546201108576093127342947203202109678502775571663720879703183990889133780694775413769962176886282220195438611986502553423753985015479754308466635751543465095445466832691876084093327139871614541921470235765025374774242732878212074146132915040728706291827916826031528698444690100535357345870256303830442005425448056582007483373780086193068370906113756065186855745885583758654945850523084661173029230462611491967950058996105623594498315280555356363582101181030124973659314079193025632585469388235739494853199638131211999294451525189101217766238248896084061131890256619159248424385959465854283608744476310786064374136714902062851189442692270162338206928190767760048635764929774840236151084061222922654604228570848186026033502277592865727994413593614370731165765199402800039525541427983729467057883269329813023644106103708801045748615048530976315477977489924938749789535443128094351792827171402674340965691706182844899436499590964447195320502798166491526853463224361061584647012612527590487584803300528808072042366371342737181524222858398202438006522042074114228649481128500923351481807797169569686555807493203121454036284618106670065390680452819490797770126641052124814897091299170357515448480645593438315308144892153868213360841742112825463701464286247929982525729235714934124111765214544207142001067812561729863310550178387088626737143106269062391685278602800755237276686447107419949959303059997804649934883960778870427193699936878128226709744016015260276695700721447574673448342317501493897605219919613137561806726976648612315366096301789831963593666448056557964165928948550006310681209500621331471050752218496636906625337314164384769507823609489486719159718457962634985870915594014864401255720374739261339802645197885607278282565584833261907123945708071350662070478102149048442906910707227190497381503181824533524962532990080698748757456650041883752667514191470243753885476522813630286182674881275418260592202851917275215998074419161781809991281065763434839143337741464232734252112005258655579537648711326671488016070512709850298794174991266272544763112702497601186505488618446753637787585621492141944450797689115662322314074984936560159558746552862074231365153712383482858116282534483205379542020983861665931067942023990396887903684291089504781845284061154084927544396946990555116450945905676088343815266175210850848855633190743928894134322442437052583103869872149279497817913409414935582026761630947351192894187771847580963034998240281457803639129235812641294584677596058155808805146754857577643987033006556752456994801947658488324791067168076177491027574831090784758454288468842078112818425017744508480212110146032381824608386013541827702675935174094853642004328381286113468634171905461754163308678368992032599227416882483536557803923707817888542983507628206108859236896447333495262608067282166228020708534217477182629727970624425340534658104640736660102343690904172309313654221052200228737096698742394411427715802931757346131825203006011240107137540195647775176112481985485690844455052568095879331197142570474134497033241564587617864513432907858952456784886732080550411149691102238456681889312973914818495796467561595174916172480873670316649997105148753195372421707557960530820914740212803870880165453048659461386291439833178430265017907370974140328904808533469107256105675951817851068171118604886745076101151579344759536298680730010359443356092617668143430674952714518544542664873912298800109753760146424256252655155237678048496677358108072103147609779332138384426188119731333016948125271253685078628322799519968030585436999747686996010153007661698339460649987275227136)
            else
              if y<34 then
                (62166268356482013140468243772285187067599646097018148814749110364185059355692090418828146409416197944181368757428628587216121391788109494927677961439941114930942349879582958294563625691160571280867185738209508708996134429159461402385166365049980176016506308978648390759428630580356567602174316025471585496452121699390076634694633393860547703107551291542355006575001387605895354536559707147579013753312848289306390940634504539745474634842112, 70124138044169650516926637288539999021854722343553675028425260783944249421038729492295189153517597461725873613351766670953413927327277893081591854664002119090616677708601713563492731682398955325240417305146404643678250119100663699703832961281067699159463607919796680863588478421419598504388281275314613352266592274755550053080653068846748030970959754652977702621173556857834668501686641229134753375452272687065979666401424157347636594431524537757460212919399383016658034868987207474858914090859717346342446701893513868611475477180900743005541067326057121861577668404663777464450473512436573347824215008321970000958937286665987140803574632992781635673919503427856451643464097341289599502161817206318101923187357568390144411041326488723661920514919389442575039320792382299942938124996754855467676862458934312801304504934331243098047612082819007619598443210645054783272487819178643323714885389674802978306320144649109558115431431698699679681526213169531553701264405730045596511926461271116263785695148365943547556971708763418305527573012913007117396077103370816600136278436620809845078454614425124468261522245012526621230890596131864362836801076914677766506311399379661717811963758013341846692482194341172143032717708590879149382394229944556823164709986196845366828458682225542138162835874979856648767639265263425251847240354690381326218641297176037555460487521618861133918880453890885655980503725864558107839893596260617901825919803157575753886705666799497957363279618293104353004717262024480081904074581614630411149905000781621743187954420335145192436539130251980980037456900015253694534363054450221423924945697510785214952775387795624561463791067379585903944322889097588498238481053664683750734335673351198552708197067702872283401773648440773316719254235359410984006141851670176367851470802209580875391655386611386721010797977594310947074035245634707132419224782176710129792772340199565160362767146822777731472376732523093573214350679198520624126807737840986557600943698217923581368273817854968038094619759029215113821878638216452801170646520901144759171739188804750178989927619729973609958854243532944873190134473978696460315828555027476604469452450143570373197588868019906564093187932020272876208629327857477775711470125522332561865357633955213253967115433662886559120690563469489006114817118544890580136311624451777164970009368003515482207617998692397787131576985873967503967634202307330194809891858465230869708225099047505188667080002343814628205681267505215750686704999680565245348503819499432419145240800510715551294518693047306961973878483133129138421849811480481457920590299614662920019494538637290943041517839862075921725185679238531997604455827050591443334198962284877836819876306665590416189505843073391704828107808839934681701053311285381532118371004448929349591880643548580382158594816264824923180800271031643769019834051500085189903140473735522428963588398799554260620650886321299721242908812880510400844483531373233901219557597597252299967329406910821882148019247355369064738549629454655364500236825269733056436897829282342096743373321814605677161122951486550052522769259321282345580219924427308747521686071586340465922501636624102934914150575676057968183283710239024869395712058205608950298446005922913436756768297824138158838337994927448577212236519252035513593171508925006119978585541162044863334500174075133560721077896021453896847001316743710938840915843449196959980448384216114123784203144120610349226712054132966260873398385016038905198127041944584879347873762883579308019181114916307061822494203531390148698594877180098011879461860763913375507390852501010921069772442436575118791788293484296843610816779763403146942048246661276919797127082184877796986702151169084284163149607526072037742040144241349928582131668012399040063256399224304118524814045943792204002717656693786547324883869835309081030459305886775688993822851164277787534311071481834637117318350839137692802668771773019524291781487227345743055293857026937696902975488466466402547104590428879634820208046026920882924932100135043558325051712048145397347986823044170943371021603822401776963259286370743804118181872715697170302074156905724021508487468135651058322479683315631291280767803223799837677637700966273151586882882474631611500024457016236065734630302537940319297066365965023508101393869292409550265722469592478602607975192532284269674983293866785462720879843814378255797761996602402245289676151779465092695881266927830619213068959903732683034105581413684406823775395210958286893550371659824876918118298621704411892347882574212257415286352926938992285052333538826485528420601035284094862910241787929404911835353348369703808754379546873011848562472193879324532486376040769057893114539729144508435583805668484188542790580805182170212734731242122784452247961589691338821793304525425459536444515372768121600543733025224954817439747248797111282188264290977452849219851167371252312920335317692006680706454811792320356913830919910958095156187176505419835337459573994903400282258711996349052546490672630176035839548923120390347941633520491157194334052643659876989467427178180555751334538449309441697901254138366771934498697849614365209510364239784884310436336156342010974465938696964236719023905260533327876811461060480717594072480306767514181449149174463544164566459426889331764326854292602134190603891638122790662091194101353214052538162842985454070566348343641126511635432063890367042069577598884661493543168027405665123292344367205931984570243462121986806701386139559059777086258063406883151998212837885176741158617706910122514375405193893411067155876051528676200496993999296395292486797541690703224439008474218804581890809585481984375423997344120659809733157417264084729673101348231270090281512901198352389910349170818929424967605776398391970982038676713623473940109364771244761597507457109706730920996649251736090078243933659669546086639582840157278484756167635077207223036493642293882050925697369785463935796546788432349347863659310885259879584074196455059402110058061992304000141891192082506788708384514287487659533639541275534472277812443865083233994205020354751938323108404189643884465475580870532348811598051781313366313604520038392455060380112268615118079261399161887200993393512615314677628191687259582387831822112327983201171972157617829666315082046867841223166412447568045611866152687780082791055179001655187165722203769133141570635614366506535099330471586879011322171406521740393280684600502659711775816373533546701590485189392151724983128217612370236319377871160423275567920106601781339624499249538138927931904260065656031448407674961110407265515730770748259169439482018299857210754395513078623924751632266228319923955562780696129598089971838590841836844541911276169655335616437937464527687315900896952462648682862018151136324930803959040001750206522943191593130753544715940651693249841181080905769866208257272194079661497022274421948839037472482661348609627890085902939279778849518439993332293402514780484762324095987307043925229781239103715283863472947218360333813754505731516516410342200720422822437851351308050939323280457095883503692568879515661256027104935357518761196890756678718767391530989267680372454022486420283969526860057514191829589593731581893595772612803244504882557315544635317356848615618067704233914006492280897896640609361859699180472247096710117290338712280379228672477907511611033167973207277442942886632892141545913938059115684877738365658273295451463761496905526355689472)
              else
                (582425940301490281493299071861154252593510754680510321706259487885310548110877824659185727855583483211347661000351258542163195193091424018502083262960313242337996486947102445275227518340971075182947372218398092412230338180683071603691762840930199760955662136066615915005516845474336463910611768275495380577399589756147862502194866768437194203903003046435810624802943721921853945985407465079135058209665258304386821789545488416245494374805163216874635264, 13489210198794524719168107147905790828162884360129154730029285515453560291079864093242890902847356707417290151024474732321877133371182649358288732518622612630580696808242939408961662539119464318549042463644758376116117203900921216235802552402467018118173941468659317712140433932343388962736309582470452385069245904334465776177902080042990524854045100248242171570719256817972555490488902803953885034289521748793082221797919655073201780564537764449205272645128996741700249403771650796188444978301205627806798405057498287444107823473645691376519801872274214033722834770801970570077748546551417983222525035689715331348746601113026709101979974316836413820031110553240001517887839687248565492570516650885592543846449593360251872721213825291486266823710431753288558423732136209565739039009092851241431866527503347842458912938805228341129203185100180407427235242040485006984901343008974477330754981771535530646372817480243371055295507685548253724925844911370086274650407056188767303818978340037946610787713832045202721153085710789705338135872501662061179698722448716630404677455578060633818103941077827870531302053207483878761572857053351700269856253289953645565494375537668971118675894338935893000661084728058841291375664938271447038305239492468186733598035150602094868380003062568772850449658000652398473119547754124399116028995969369138732177917194860633867969165236636898599101405235879450260990672560510773188137290562076805821882768890674152089910653064421466666510204424454334846882322544515662299258420468561802953396397811075022672371072205694969380294300527051496534710940580302965785930545181460708875280326839239026792263208767809326674846929209561549097190617225462868555352905629185171476984991480934679035787753559479355633832217715571224742833457073635829948047277184755485807340082001764498615998290415062977060450631703447043071725911636254136911897194297475787790222357803174985591694874745546912527934567298175473969252857875426894445388634980860142320367580142094403920498070489877335103975392761988335995463551201883937812252673108343617799717024010848444567374120158838798926757496946725447389575222157804472041054228432886344778652546013145235362352998935409642533662070060092227443510219809173344537002273592709080137816797016605199105908685605192941783696393158053927289050981360179899590041383148088778222375341287363480429894852749422138327358869832823318022842548069859233970823743349964210338063230568317210336761296851399312014771086365488717463119507989535508226718955920093631459577493203694629770581515154141801026989875602472005131518187071003649427288405033313896862061168619977258164387861855664505704720506294995832972472524628023889103690409291322978445945775756900310160038013528559828790041363472757449431151931774218560235905715463908509748968774669816718978888761341311224424367323805441654808271986953673472624223076219906407831599275785925179365951116982514741943176057137918252123358258117390208478836220352877862490978810113884062266294307196084110426682380725669404640642019166365104779117111822858907136740598039313570398784890149255559604314898093865739697773808280569972117782347505801997240292112614528897368283356513950708761665973662468397109139254914035213946632220637570923260077948041898870142669712078942192468242963096862749934100620355212672867733533904145409919675811725106975173887534534828321609947442499644771939645941797140933052533230145221434492065113886179255393821300822524064829987162164534149992108666960664709008327189035625889957417653821055174618135877338071689404087870551170370920749056513460476623953048288643111739687932482010268629560524510966835562607165778982391710298705611927891512696085845334092331724033501799947730448004842978605335820537923897675178050992070852707063452424883760065048292580173051479355544218591099850210956309504191822833383647732856855618744937520892237363613678715584812657147675816670484949932014402074794370741042285795191851980198235207217903285320842622444478963496150388530477573789500739341404766923159054401746306020885969672293982775840275725460549437957795528106889614201732466074933106905810603644295341680648518201803568708374298591642118681833679347530276657900024795022497613830994123311870240989363820022613341945884361418974386181025705170071566749596676381116176307964335756524250478273923172453008777816784938836319232186235853591187228464506309871157609628708569670251157113375733255986386957531132452943648632026437497297369106886845828974768710508746377909588368759719704241811610616184621405161041446710471552159938933081009120877539637635726797382152572372407121151899020837435657392162076430463974945654510670729939232100901568008258746024689876849188145444739375944707601618918416983842104076979550147775476425537982044737201431919740854906006997845347858291305206107165306162202908650374122603804296034386391794667138557775608248828308188793789601845330525128469172577071034727667700543997143543878625442891256140090232625609056767422093334074323803258158958751597471331772417170730789701012175563682440409949669727963250983517608869310390471166507534031468848397810786043475073960470264754073996523767012122285273447214459856024228318201430607801642040892227270329286917710532272544598901677920019290071453359264923454592825157734769360596877362313019342268970356524544510953608803359122237144330769439411899318081493639929125009936811817506681965784122851213466308932770792607629576379514856874386851674799427304055915515222516754442068614374793172163722024893707197599918400857429149668243448456109836904675545491712290061003059287092048395627133823839102453144738142508454754872813200173702133875183805603801231859801818842015153900575771704011893962283703995281984502865019671259093260601222475637358067487237417811013454991740521353482537561269415114250910774225125274625551563230094917927277131506295981338484337752380947815425653444691251727396085132674344827945040319430930888242569706304331345860399583628511023039494904561360800446547647533702543455452068684104070467503302963534723452354418354087012568316359743201916511927260589502727936537450130944012049631591952427659619069925481407567784573857917938887851715521904575995672676145841287717686051380922319865976498267771761532441127811667150291065899868532710455314320968498596210906306088051923874422489455256443232288722297695108071255303051631216484956265198974852697375512426340319067670799328063013161149773705848270189815430795684594655310495867462042436797144850278013475042902937660859596669045694330696706361409012970113393580412854563287794377971518791945426472263063558333061883031725161106133124296767499811205606766520550497428869242585905309806054222759448694654382626528817573320540855370470771102376211130279027483829213838303663717890284693237371488240573460690025591616974124701779952106901823554819989159501427373902835637569361281068455873175016316160920095721905690057361868234683553023012153434983345379904467855148982928747318585550926061290284214136034957254056082359225579520148103798713690949812898022430528216883653221219374158868264547363072179612933298020460841648494776873851041000998498396876900899749517884046213640308906536265175989568345463248659548717408057491643506527746908880802183080299127236242547768995755403022344514358103330076209768835187159699537605838241792)
  else
    if y<53 then
      if y<44 then
        if y<39 then
          if y<37 then
            if y<36 then
              (5594365330916479338345010524704075519280220975087244270204887673142816499041941003926654848309632790690856376038469956495584775500291718267604923674716085442616788688846514195339437467396311932150025372782944200637197047438566024425626545259610318572358609333244039614390325186171061966824240396285236464441126773084037446116796677737711919836249570202782121514506914112265735540252726269947291648887612972027909796210052107638367666283381662075681272943948165939200, 97290762260586992400956846005456948390945140849008517880630894992996667975033779711630826298744997367024112359641010002773941298148007067030070250538409069561442725574466199689547002122037618232640081108603964506184053283363526963421892892194906267672328969811727633206826010105943420583305926706054237415124929340071216697413682729040413345614596014734224804434536300891570767722414815052351625929133000538530426835081424867200489362310676174355760505079226251887520897399127525555966597449123723784404165951181371677941862723577939171136044702915185905308057560804797166059434374853691128183221822133035785968021584759497296986870165822745194955504815792447489004351857375273893306783572233253011202192540557334758891146150311207002050176849897671560950058124948463344430808417569294296905841224966481635974278975048369919726616364302519520538231739304251258367372518648381947073329880528427775894111162437729431138146118346403305652972527848067445451321298704975945942027203289154825058615575579700888305631074762376396091926766743162830283601846030466114641251498479780615234596508619070192158074467491022755413327854090719899011505375454733854178110578773482251798358683307812681391411105051387370700454373161825008038089520847261782209197863766538646952141724993705073972853463867949921365820243925329725651355695777379959067080261865741343958436417120056186880379889465213389736533149615958265031640395796411784104846274242349399363323582130603833989999730629067194383969201648887091447306331606536821762622890441142703883909976127078342664403083572757725599301432879260380286073138548920197465300024386545178491901414464792330805884709122375408157551452977276319857729754621315199776445128922344233214736876567214871832212319485702143961129805224930013122479136211699173741661821402922444916489910186342539444432265256583574438595085249250351252742161813336849453014854667293730961675823034778951418737814660647638980978928018293590899714548511104026015836252866588798350699277732626791868707402519413916502955250347986853705319433203979322077064464302097514941806116444326022896162935445546428652358674026956744351513510063732195238436878911994340649796359893186171918245244036091833079019444325578316501985398025655528880750711666262176192665461209278818046212824582174532067626133814122787656852164470596303177475565710002766116571822471937363063947227668565251653258617336016415650994286696132335365502520484455117092367579704764943124062970940024522736419830613088358745279207058214342348477884178234763511797974968695306587209165661297073628005004962954536729018704669710269478898732544609001052825632426066542831180628274306124681411542843464424039548803614222482295680858961870968174764669032411505479099628729831953974245877759648648784708169211506133997822189723497591892313383490812229881676659361167795543559794903845792305048985144664401203218409703097445908938125166019965499968535075560282539183399369630889052122795410819985099657330709538593798332168441273569240403946060383336620729549897546566768545107253661861903440663597677852836468636249880659360439276942504559936245148252664176426651173516374306667490740215674094423969226907126131581050920798225509025033711654243359894806689329141997788483861744290884225985461137739038317014519167060005574706554914380113164027543374058196734998017673366975518128636203433638906214839571289472496178538325196979963462822071075590583143007279075461217160404599921190423611698145173351352259647632905951512810981689835309247339022120788994798473523340824553340308796981775802957983475019227289935553612604536495911075353992024270851366257280531436968642823099506361986696387829738308516255906066276996593433349394659363010406613797622878796816068549843017944092013891420156574264512360583197145641477138596049785299043423608940975056999210848581164364304986122515653778039544362067495068259549464443195647507031502321717585062603961148529576876869076198966369701387303741940150256010030550533425623637326629526492524861036985504720634228631329992156490323284758724358755396155882796072947700866802734946835519556972089082284988415001620247864128579075315956821212064987762916746090738419097908391408924396110948469110555642765276894124925416878605747348949324961314549816550978113765873819269353562896705890909147172021524435005963976053331127287941055147044252107358981613704457437930499890116347060292198867466044995760515273992114153735044192671422315398231411313610869723419900071600671784560090822493400065035827504971311256280576479935215592515722325793581525858924121755162898408245887720625025336826255071890444680813311316151051737502280278192790672385724736037170279113049903080447220325557239396236666245725424897198428603932656292654519500173408390948531313889398577456125581061511481925809714243663370796315039259361417778444649129060709367540180619304493875362380992542195448044359369838265869397915092692145833155514241984445341185335529145064207831251551759250233366934913998121756158709515177279191634610732101353926052386945372054699998809603426704712709816912813023686788559282148152359281002148610221318477629684797092781528331925780161865381767665788956740946726813985020470328036757023909624618528671478924287046523314914019162032182277007532223701366656002904230231632571991889148314071658845100497176370611019565372729498112947704462572186462642782499423515811848271853646540748010886685551634076353579857106997521453345818399400438018706147808501119061756973781269131316434849723296211521762959244051594376244010021062397876522816230911884681477270935030977440614748917308387334799552489622049093785670032864965478208544827369248096949703633039343646222648502946653776132318647369712157676715135883902896727775739415323468103731415148681899428246974389368681013531592362979517845623491805196752614730473452353777109777144711786623375186188245695204505206453116408561305961925470673862906382951829850167940089255389045021663776443454845525048991739590125652847961884689673654913770178239564153171392109041777173454364030947265820420747037646865768346616527558008530466817427270258651308970467953764037107873634472386710139995760275683868483763010184712044575926328019487123014360356410029636115107823913781504649148199005719590508310123920085918264185297518577566210081930606719899854555165589496569031874049200961181789361892209615892574815543725099099270627948078424780529425778122840428301718649190541293660867236636182515793023642372776304162435472831516337803555987105706652827181245006252009168608400747738005800345880561127589841720647244011654052569344614025753879230208667594925312439144572236508502815691922651073924524139486143932357571368216332830407634890388936016073995826490706922919709673223508485024579584794508354641261784834759546705868182749600241653587001607974017295486965330531620059703839281864132608022859946518167411564757746237728772803706771279576226984112488804555581963379479928695948634809593196085857835738761427636441456160990790126855392730838544007197955507158930145165879816231579783332244953166243680545227731419856792834344554532150893053848704313915457629694857235186184658120437346465968079203828867011969953215471403304434098835767559834584610768076401088744674203053132126779995391688352546940446533774211813493859223362648612120620278164205225462513104120721156853867336113049637810963089969770573631273726946324553782004638709393903312488299703042256021593538510943771812371739702916714140785265919853387165376556482465021539796284343615385779664573160537806129817672963977568264734333767838870183117708874362517965642451528464411994900038616441332057611920518890099338174664694915400963928740240954431511806901157315596722137035339492261041264927509347292158135980014292747698559953296942363144727724348977994868327215924525767607769224490737344827974463538632174792921039151371335985867235835742440304925311564672771943427029098943512999099181749430817942391631172138547118917488904104834996029117742980235482988520535512098254369571375309971075820076282318708662129426783279994015835120147397466785209552)
            else
              (530781683150376300040007451399784082807023443115783067912124530685471503617374542509323916686499550270253768484646414999115895595847760705257168305650239139426122060614128469279935464878118460730999004352273509022533942306038309215762842016490902993607484780798366678660943958008323971451336699552611801413318257368729994274802163698881963918208762458577933770213019379329778551528197741558619771205713479309678521937771919401563117939591610373466882048, 106978083927512567432438066879967025147926387585294084994721929500124193718940013110786800567230755816634268325562176277228407398974398593355623266906664879635660007413922281135225965099305397616964322875732910174744382032894382972000082625483143535574402258383503366172307109899929870957534012845401152761126530643530150959107257171198204973673177674383967745667670667406582972118026428780144478335704989281352400866376251793852029805471350255353949274811082303716041728689315915112737151792424038152558024886680947640703177036868560698251775454857185513031104634268413944287931031518083826060699258727568894834435925154546875422846246422255236332485718329650445701103412988658698739950905293470167228944076384620482685610643578775672217792293134245181909327366738421843008556498739793515758480315770323836103559471198944081594882677285938132184117238878362542676886725859842638820442662681622520209155426134690750562570299699897770370814842089698240539372240675989088716432957051224795302315128127127102571410480492042932837320773425836465275041352867597971511408550983351151873773766358359938239599561501519397820407322978741962735723548168152740901579796533226922497963624717768010012257106773921712843170539219841473749339801675655702569077752281556133835500554713060919093075887437474487371510935256997886107770809581724501016718732225200506971615253015107118457637550784242678037828623384432117005034281659866099956656191010107150122749861371069640291606414811142672158687083306042033060414924203084816555948096593840233317235879194602950387522406461065473834609377713487965921758024644084637762282913666295658961562285994396736767111507356681338476293092306565814855253631002789491078372778399220112961973195469431779396813259880094457571735330133152095239539657233364232733269008604664723165004175110588673085366580395785685649648266690432837780937062582686479555848743433404781285278922127890315708086078967325409541688896735721881851244083596789320141584587817642146291905582429503381856430392889579813761955068570916116410858344544184586042151590623997101225391323858053228732747223974778305152656558997301627330224466807957519691569986527338884720171188803191141698317334593197328348548894463163325511166226644745365425403016853869346982148547618325427906088622629200511194062022418923465515631802231052480035021667961260478121842714372885499578676951392981911196046531642797488686470611628988334416068308301599657347413556301968900833338919347382611497287638609059368581590556517801284534313460168008590090771589866521078987884107042825577935443408386846817306930814217993139620766258244551279757872463433106212504904710001064592259229236263008739673200617494898618381946225236913467534087993196441805158977620139193784057527689847928333880866525062446474381004206356972075689384029172961235951158158117580713049644543372498257836235963461091145372582779696527062961164976267625469938111687896322240983013876080447912250936418476496994605820531049996628463860910728494485846798077038918339108654228582174912839850983140006903757796836463177371551538074064695635453823534350073312844156660758050303829824462141339616498135949585802257984299652698209750900816346628991776484773014289566432882522926060787579202081830873168526449434361617918517984398551913460974170561832559977329252675837205924781295021880213952654325028577558592695560764188938690089252431575696848898497988344512279232606871094518158223531512903745698395490205068540890231930704484076393663013934622688023064729487996651723633882091016587084737670135229451648603748252289159562478020742179528484369440243888014668667819000017525771317073703251955588290624866550402020406467070993415967372780365982802113676996211868722850461691409580400858512682572967324568670648946391130272209070520741785806927471816858310878102534320518139437930195567545928498599777219185370607343331111641995135537152907142838221483868211450568045342249682160078810070292828644514595487656373946161650900097865156041951634133698318151471280407050859826960683371059756208591465352443695262005427191906708074768035846086243909898808669030587568094111032891234928901894879432257835936299793537855446425450444853862531973036770598922225984813656734723817081645094948096668081450468882141763934464210856949877675339223800336278135380967160007924494544584611081221372544649087927528394455474142632617609552635299031567749037468118306445639816016241087243827795469243065622708523517460269236874995597575556901036139826198830767948201618437085714165364473139355395544654952718475439463995850602005206115993114209414874615733268132368373428797926886815143960233887873716560712795851354622559176744904097355200837435815489927834764743601775560101426774410514900274180474472569066234834856928302475803049736568779644542987317285633189792545548946352816424782208502326701521549599843657885931215648971997809361925147660788679172515669678739425176149805793015595640643832313351097333164005215374228071751905225146424966236690829671435835342701977699836357440141667048050196181589381063002401612329587804612508499914387889309360499279800517823383046903728757534118817186756811112993409060614326326869312835750445157540923426133410549502829348040170979093374952624461991383093740171440754879390846280900292924778424526947704079551447909981339396635817669610061683728438189579467224808220122168587823333003285439574043754091315486752706642141832120779619315460278436439644851409970393951797673852939778446801434728289398159008661515097522745467227629523332560402267482747132689944746152217810199030700763002777469843296261194947198124770137017949848474381335643758260262823886093106751816848744368708910251322149132922223009384600188151828066333156837198566689978608947338642860889385406904852588574337026015256981222062764491829607422441331987609680926544210737784119771267644164293518623610787268859566289964227119849635604042177062633451048128819450532292316150413595013796082108218163780451762657451374800216587274266974593095932036889166547826986535820965897305062810061162661440499129823372924415191835066400265696343379376939407721140942737097082942460252801490926923408348277065562350889539405324949970735482174527286553482971886148817465970526101590580301800715938868202049177440089445010227852661246952724351787759337453221500868150580384740744344297709322619839938395168082036087135279993467803429215671368070687026319792146035644672837182168569330094648245333767816126741994640688336492109919503931126204608111542615766342823769455462328295680607234540693599628435087045306873873806537688475427025509553944338364905745729068010042286104811596702626510499901485532686842465953)
          else
            if y<38 then
              (74299237030019736419028117167077079334047142291680078713824497256170561611846708926181498930290028499221140474099880899579225557373591040141243647399749557795857471534134571000660673346063162752805174889764532299382920236609153600950666910544210409335847316487543461947380574382345649022198570376082350078841158064142086049890663354155494619248741865936074118699786395338244149710294130623489082954799759277600780297031591327762491886665728, 10893528236126342826223758342564843410695896806838129492427856036109933084125098434697155904132827224516658911848129873544281574782489897781368933935803193318190393464542481359565867056220050301008681715153739048081994714652843969757746889999952995429541625169937564206536954661106096845544371285681776780988517066814685080683828192105796321635805383930605990531040759898035280607668514917297464691829376629779899264149322226917251361406445180739118857238689503150577896112994424472712651074977499420777549550602000849149825062174381365524284927438837155582224654430695021381856024012415922812483609018709972810149395741689674174092757873401924549337264477755749876266431698308374962260864608372340330182929597110869366671861278564357079636938343716422209874877635592012668537310578494740713273556497740877344221362447977637534350124022153707699014509409282226744889738524938156941247221854544583520538633237304336918226134182554889619704298323253901961907625785826981575711052255540951245357226120626211971667248982065133858133281071003236209828763562027935126286967363308289802206909800998823041165770863915966312729911885901954209852995384864881783558850784514768258151904440729588132838473800299347637183616128786692945253807076333429878929538171774499300284026883525811918645233078236956193868351719131449598438234518311809982776954535581085891928931891390833043858601042815330663364767215292509465711510298130298334732558203369067219274939870642629120709630757530628699874808308008563280692359606607317281806656770558424596787906705046163588644466050284559708564628849225877177694607596338206015677610249538830575935920700342505378205685138144279076162177024744298446479487491634754184366190166593474699996565572035010036891388385651355514547511328759125348975074494581037534442536494240047154155018939611873740491104580179434338487525997413421758384903405230288173501884085802257763302401189794695735585125294066693649266976832409223363654522258406781354286705359686289373137013474853083490060532619373742210244639894706766995245071122313204441916334749012639775635126482231847174466004208240049248910502866175219435630039061015511324132168806299815677151114985181537546482285775940827750703116628227493150194295446233721408087180568388340762300643475942194701542437201200689716572748475206007578606175601428577117381586743345976336149324682342080745274537452458321281532132943217921922978769409146433287331058261795319477952933549455943648088936838714338974693359753227018432223488632232605401428536052452693954170917247243065173257225369436488075305613865320544799106818380150887070506775848184002082568967283670095488960435984083196674142293916272997565779597847765341846570742281131976047048799523403094591421766292971095975054504924896093396882801481044725448840941861423323852363023923957457951324973967399691072875005580433349724996279821103197535182087448477419502415758050199507178324670290172524290604157546834959926087041488308550590223703910693804252826821141187738699934086664043079493253174143457268624664890020893141629765156224037675487966898036151594709766264578504991166297640776020320803052928677389770272159762115713793980745389670622913263906996950441969150639617396633218282501822767575211218815687156614011613233321703985200763922639740962596517042758281591155379983464795746903006524742936055637618101523092480461797825560459667029253453452639604962421334088966513451099102229364225271251750160993705610531110929734761475482931620571492917798860712643480364376042431248655436150105656247142264041643667283830335676679409270500314717983028247141101791137732116613470945086810755000010685538431257262940480637351079147929801396285529714598263306166711984336472884207874462126256199310273238971929310763917836949399238941963678098808486818831569649407250120861274399197653873762875717993758580774413543335898376984263201250002319432206732284245709138429251114475605414156788414386725807750941951239043540669437387661459931877592475593401703337182932999907861193261810336459070636035348160486396149625822375919243069282805021730098263713182894533616092733284489479190125409009730040028507406553743199305001398842317903862070962665589932399386904404256282148666362413411467776112395531275693388845457601696324178226312521134633112800824522422386498222788518323316493352483999732342806267341896210414941287535074918333812991396524640897978888591558155055418131876177007880395743194793829226282540180539099544519033691058629988591352568012983116241717028502269407582036586771365495973059128481473035033970855421430548324384281543627764175558375917874349078426244951152108622509925854443731108387475678513529413020714430154431869030399652383398462391262287535209111640357746190616773346551517267601823660584550838988541243057320178939120635204391743157668939203043894796453180504769250312630024536518791557451586446014456453348399957882158366234919915146284922751255689630851152682168634299131740392326288629750748562077267119830648290864716241847937805086978882440584058533003966978986651575242835058001272526862407910038603756935266118864699418853634334728279547634109064190019629749431611800936017933304494521924718936829463597092354990866915865397930254814543203575635104513676958708143488559427903027440138574500985493998020913281555497674725802565261574468978882029660210969437372478694066797983585310775125462402808105321370138039466488274386355062699800335774039030562380315995220112314349333621962334488870879874214189635721487802860555001701095720529178462868391067233268661970629000071315522685035929567433014885157120044907381180602861500430460396989327429478666825654870993968683133519770796150837420723092675846562536928816380384854239283826048794044157911920660916634617448262444650749278054592611402633639881106228015503111623850317854140178665853809952899613917736388026043006128516449378379734421034106319410780873231547125331804421947502651991546815327277312162873370874439247904820518919668309343440915271110049187628185934231474285514067814877090546208086530340282243283342046324741581649372523280652171911509961140693648107361223305305568136912286683227412143048531892605189151605786478736851268147094239133817228669284223756516110494455935701224937418392124405393085789118382928924188064482641880672228564439276131588961377916918849257243820994443)
            else
              (8900174468046709192541557757442357958179253418902792658739788310284012372632343321386493375180672473491363858972528389072706213220571996063411197186076501263302020603454222555336869826742176539351602679263079189154293552995544137079291357620017955881776155215320491727152313952025304299522002540477311802405431916853770172358712961202188597169600719482004892819010406852299240850424644250629925016054717851602196035546455474176, 6639376536225063142669185168103804267193739746495131097805283560091657209619452858643198565467115224253272532592877948914716284186532858612169228161106908315151661377317617545370848472390341566390968184710066252752911537198584488309195622034471898587843784675862225757292059004769133215715048079819338080308494691040066799653491956966045653115515073255761226109910989449995182234192796288882965469481097392742579472632274621808151198041700144802755365397523016010523966339713176408179331827032088705680905894934973666620333146687415951193112154105413142331861755750458779826651687801147376686668164417525725692982605252306082439591592325846602427081918692787491745805696367024694360670824782446109145705617071488716733923637972114919130525872708935402514764755668515122482367630861517024360168618380075284938813693487784745769247390607596201247312052640994665450457965088639403632134986279746270977262852891624044984306001913087802904750058099961160160668731272150047268781858304983858670864188134865617387709203682333056741637669858964174948742253746519539854975922448429260164547823480371771034383787537681514025361104799821361436995723270986365193545429745202739586046523297140465670251931650342513894693566349197068369277762303783261033442648460086934480561375098905008635292223577128460737074423728527158227071656591358970664675117954868049475768512229031919308273365492907023908118705486144604921006215702623686284362364581852194603764058889505924148293223462189918712460773518298581757239560380684367125217679667339512023538497578053506017167384025451854469584488435102556694484137207424854100115403065206592034874725445911362784975971909579924892475494661072267980703675773322261122496897736293618481037616597255780234304951340176512861503173389655723341652844633043728553687655352923305253564625133782677156500569052056654693516367160214698240206591912577567327607957800507920172770546101311729422077196817215945311814350389005082539556223813975198581151208876802472452048225212930968698175606588252669194554987741753238777812904277132823077628748605587204067207351654192434626804509542198882404846180674562551219306202817989911166510023795377094833845638004417526513912934594068205257594078049997301883285194880563008474369371262070070808902743200052335040663745288223289061547729197356693864085290808138267815594829887407307188013313273088698104582372263857232421771085106566838917666059309629867431619971423367683070598272073378667703970502291418237995800727268091950742266637554342757151551782385250738765987230917374123378387659018910980365137856355411346111390924294013486888563749317701603425166460243609116241001862288267087425746962472427408509402044151989595356988377408797167200485931024361485518664515986880175265998662539213499924670031623692933109952213154941004838057269530497043288287902439320869774816455977610484131365185637894687016721584592099620968380017649982962957672496638378231850197924242597038682037629703818297560344495039303844189192330085503873560144627198692627008060823495181837865776167592567520838680593169773023626097149128885986074552084503768403075432521880066763965457991636894578387433542602407835606823609453307502520895574397614142825470277844594551275786362706513615286942948386871285473962072469316273103115665749106724728427604143274863285454725242592864186415550271618801833420040916380889787958689116584047808364739962632546128384439136598062211630149386412203744305513956919242260761115287270454067494402922823113438431699481178578658005014551802227671030363690482753225619195104332164042313517685313503636593271683492620644382397985106697238026395861933578563755973666494950287754503923847116919337800962426130396766786257138563911696701862719136681203235702323395079362609448373681136284452403706786649257897628830926116429029947573931544142643342022234087074473708050712229403814255166129948775080103028755458636919024902017313413197755305178875785503964086185367825956862638289874803020099361998616349398184759383845877764043517489716158072066049382707692442230814170508200181313779944399590777461358244670291780583545136750276169652577910874406319335342894675312165089233326994504434244235514425254977298585613728886542611490213627525312083010423110817969088109787523773761987723170488273194954372463689989973514833740978542817271506053077162666161378269406992365945816535705040715219636541770104345693585372099717227719701833110613574343212684134442759112960660349821770074638766092332891269322403359041845742460140820509360402190616182432657822622543315823482444142962074227472266060249183522519691354740666123603948064268787894331725973372028936653925266490360098903039609237533175093304755350985606178102938673274418949855153820281495907584518090783395759047776413496575646212004967798330823587639824169742628707344491420548297598883242736021863081186031419685889192959370835437703099429081159378253170185921382716691223909447675474101819562364942298847717114231257556251961317803279878560636286028489784704306504852678757968241838222902079164785425957219236525434159661038281264667753965281761131496797600657111305970438717926292970583890995346708917211830612462840731955858399572184982452166929149755345810558861800396323862970649119974270983913077922817121633794339510941355401323784685428362631003096082065876186527882701607655288603942906975702640454850101424954319479418818663335096301965317100681671368002703429867219123067272664551052039880560781633917558749768039950684131527569879981048580441115074683156568387350759474527837493808022636408811605295090418699974086486051180498971104165408154855931426749839117970950246124556492712023932391388545045352048122930523570774239843763505507901845034802850287824732146642326763591133047366231387329376042830972730806459426143995877577472577926488690889041497792923494591807938396028958642037094630052405489110729501560184002828885249826086342917206050837650848831024439864721428721355281966030997914578111877309147765955761313096772492683283992676145290449971672934395428999384964114866765417304392)
        else
          if y<41 then
            if y<40 then
              (960295155404825305622213250503539661992814732177073378237210917214633453599847864294602355705002379847689119471369004829846129045537887605304525025939728364817666741639846701356497792022531273999854911998161940535306981729353360869881196965733153045310520381271694309556665437808758746418933683450816083500037341798337454472288708937493850674153776424482303087298239087581468162293530957437336900763773371602960384, 2247757971026310275301440200993257827253216291783210496603001971277293531270939924907179261227307006978189866070479756932559281842312384275695305818054264690681083004548355375395970796861067441680610511465795276688479230651121686491928063155907648875063987908544933129342998097022015405992155011107554684786738050559230653413875324045317899393591762236781222530776635002025763939599837437985367027909788930548053069435289467877116227574231487473349140920162727837363121038701738492784068613609217093169762084232444203897224717356141085473187245335476543731582461076805512046542581536448438886352642351881803364735833726397229779543530600247619107162746628416190129317877840332235974903267998774433308591785437570467747055305966012060529280293092203560216243084341282312220289896164476402417302327053403351480029978799612212822738686410869944902895738458044331802032109388121874240124117879015566877369805940774676762708386559558315094688286618397385400300717995586529838510118636293791428881160892840109535044686605418218740318437478923368929079767392931589459924016099598719019327960070147270950248569081100174891700158223042680641069629886100873793689236581204646842979669062450205944097380197073488029908193069465211879870996284797370045321141467374903194560430360978989224298486872026554826008891091719031454690402344667668675404425343072014711207308571790793502818857592429231133031477902347527657710217075362070775258026951715614010083959019265463401441655248294945300328726347606652281216108722906368305831159314238638454118482473897221681098837807719031178989996429371655778608896788409362852330827331249691880984768030699576078237932689966931716570851497416330841336945629453396979743042458497021662465274433053961421376478268884519428971676645528237763986652200743202869717180740817642924391663482868964019644825777968784912178004159126910854006215546098208105212998602200716076353977065554573681361418017515477623778083469985605268645544201745059639535851452413701628671307080360362879428256047985370917959948957011952340917236718133683963966618251195550793217145274408098914101530963240859447067334910071128161321601491545553816867886808015817330045245921492709629962421506523678883700811126133682881510800754704788268176776039757819133915545962104309897931012526248592709514789392040277647408675459737774887297569111453725423920678915611266443471807585192655417983289318319967661791689914777609603348930121943279688586251018866375894443710271884307126373894950087821164338392262889883340647407813512432747277105525176441195374861330679717262714509663485938160024637594132660250429143942824161059675951588468104406236744328527671220372969565914429423178518338385078232131350898259863744194238088900875191545668130495349621517850015778393064882463868197995944775008249553709820363449590457238268426518829422784900468426244733668581560759821649739339190362589145783070232252985130166200062302635516366118957926513556531105495065900082404360836827070902828623242168797661534715843505230214589876862709915274603805414440541533599852834078178936097802110703294132905872836072364039268275162963403838836563843039972543116067512555781613903430181201375194868608632696943629897407254819763772258344714806132813869425211209513318164705280679441510558545680980582148304841360659872661969713212458646382233319750771032179796745753302088130599230850999554394975474627712118726978086660958298837275499780617936575654963591713414239233326163913102870016838749386198700290181973761342888883149292171820600952503172244970102628950372285404266364091977278851344561517667399740889334334246429537685856887097765428750986937333611180852951883710957567844084432358694083302466431401166542164016152028799076831437957367072745321871920257430270565700787856752443267216137778843087741982952670212709673844594844983957829213309073453589689119298430627631141694992052579572999204670072924972490230392569521568901450972903397563088277291638363158564685926508841498657767175040469125887372277769751715449396352470471865869085685006364492539572408044400580766345997185855733982838239938722733166699363480795300282317567059733764644247687729658679389760967770574430776585047318977388229537854360294251820061483028063424541423094546835787614213348273492365703716291652552812070017180225648814007881221578956369353667749860833987608038248759046756771492873614393656552570429128665468848782560531233863391926550192297252240168517866501995432714819497987510682283536055697121172483294345072599895654404730492275660370367128300801381308822022110614537038267500631747220220090318885908040620917793795730804744181171801395590242604222912754586064958098106043820396724947277288388103048826917794465591517985753587507926217639897469080520456245568264793248245762017405258228771356372581410417908608284908332676942714978931861024898327032622538121964764067046866472652216463987467854185759728815762865753989331558657898107244305603286372357504443016073158910489032179614060350388831648177152495611669217833165926725624484514598585619529785125631939216445867899516960383229810215930687549403465228511255828102635560068781794449800561047642519760755116953166959746982902910645381407228299804514224350082740294699705212318719957477284484676432777260110431161255950121208066514965389004136102320387180965826379261094726750779317192029196410878087758247563927459669942596072731938931634809715348991679727674066405273208789508979648497465766944693207374733153590541580430525846333291297017651443114324475299033629308177309641879674642762255601177435375600851584293467197606664195476673917596272581526750224267609360052498541871500220111407870998475766333128561744565821215081791602511)
            else
              (106243349805608203746245350502647050624121742135825220136737225529888091322092057228479975971118829316289883173396311444557779832328804179688790575393445305343517969273200382759496647837742028778907794067653241412709257578125846729699739227547344247070386972849322103715799463300088395846165688244889774070083039615095979333624929897940206432933135580121736739661653657026849063440777050205237605171200, 128836417612850457263391254332097079722395723744019274263679805483168178778219342810635804000257334027972485061511824620253336691229298544692038401808182297501767796210439098517408814025788551063611986649828971679114659396565754958974785433418536884141603155027033464486130952961635788925040395860260676808552599301212231167156730081702209656021524573441788394640861977709554586062395544495235020090248102442023285297934782091791231722369602331349301633249203245205822983243295619838961954219820206299657467880069668931474047706059688875942328261452694622982409796150634719903036662736753463987879630041342509980571479072487530381155897514535908322836804243153123764189744534410982312754375778372361613236224522840002749264540196972267981005925935761431383261074531604014003259440448126103577397246609889327591037052320736194121803848143221602260606378740846532269827524915215183420597108422462831743015719803512662071090519972203692803925398204088845433853558165835893836429982755097244617766744207655716982385304205568133546331176348916677943141872412796891809354521817280603652677556711328537667319681494747681245215827278029946586234461030152569628632946780036403770136330981108843365255485863757367946875562678866482623374875428279616132144105368770808513488385163701286826830196689929531081238975808286663511764343566289178566659327008689885060184273815338456157840656715166773886324490387552416356186804279748143637408042622189575649169375094620353097818267942357234915289803306693728781862299963804508344777857191775012342887474473664140284301087918992272020116098699796586204364221322031475931268067515364826674944085199149201741138704553919368316721039212406426384324552118430105613978099903854812660961562257741435026017472056559495836078330184984444036033845498174687521522345395560214886900418325629081585372363109383723848743665815651615465555990537985205905543812384390739543115651724883880907330378426982928277270588413209479225933519377853422138624472170342964721338419324884813277601173468269669725238704452466028068591533633816720097387361481263975670606273656141934390824055428292685791110876610510154013187570531209849394151370129540879478019394814372292140322868088209053955859344787026483198036101490356827066326995141422264693579295228168636479268635481728977321571575309635128138476079794425503860171906791653121262621404060628499167402030687842895151306507672646630498436878028515347995635653385667128755607171558649507408683778215073765849334447029024411176601654457208880682030818494361412411510793662796254576699754151784642546171594671009303896407549513532975953344275203988417486333413329956773299224364254838286687666150750461908582632101819359225714032264887511800806232129285962967645872289695051558390485275959163332468185825348509310607702856421078814469048115080032448646135310066515878063707152405959765560049189338192676705704140773490069654690150981991997474214264368237263755346289885425072193705581906075781574605852246043697478577196888297813928013329395420124490053653730742169625806011154710108655786091889744464523578805459245296800557650858671051606793251918638447228344856097000671708522868844701949369182480593661855641388665460914148392068719461077499911240539772594956645184599373188809580488968430149728194336956934384454564451869793692449865658086304114484454070507213174346810865317201482939876390751249733753719915498247869612519004036007484449597411219618270133256690084459659147864824363788393094507337932090061176892028186341029610911729095044035185967044119968680842533610686028216237383160321006272580689322305655878421333497556008604123644583404257203034098166405467358981694654681498908582551805782493351761260788151160237082807981786214162392805081940988185663369043947415969105109807015112834440596142487174511347715801944218691949039743545578047840139097212315272134930996670173383745841941628373530358745182952001060274548285279683534087101040061073278643016671666002884259913381424959508919139988888656283266698934104012999641402425958592281773920138775937623254478268057460332288845025970128388123997062849167539141183405411943676884276236319662900852066323988978382881539203344844797549314382431328209698225448762514776942041161883906991895531697751036770027072004641635080652443792635659705806511142882751112284900868662208063070392411317183659416450661916367806145932500249759206640318830159167283823089875906667803125839175264899037705389843413374041197718562572774093395943463666144022201737432905249616426425910262075851490672445363817000691698648807161993168728604503557687890844001252612365954118828023497635644443599319096318232565166656254347226219884682590014431435007456134080028372371917190497905269717311378475508917641562378596900737253658596513018411271402290031816477073426062540348195692357256321628518576932765017534705164559306306153890335298533199083541337827036670832531278621140287702133465756086120997474919811684206188044488855963409572647666669382836581375111842722719359594337858835252712660602617544581745402429323095327680978650542034887197666475009242439328904982416210035504251178843794178535023870611751711055320202768128499208699321458040617214397748545702264301821987105984816061981628023188359635616616297909866501337909689044756575759438358741585434456625019508068423999340076965652926404229168130972867241089765317813819638405059340522360827030634807975331929009844439543589509095187539069557173132008237186018658594907548855171227715560121279700044527758)
          else
            if y<42 then
              (10746254509123607479008395362603343485213564183687137615884710050720819880210379502457729523268708386121871970634706041734580753203542192467209341506405667698746599585831303726985596541383921564175673643757812975460190694176329090403851974923205523008894364696852716455802467646613949290797857047359367113461683486106212437101413773406874905548329741881787646332382363518348369169699307520, 14342684062362771613847928244331082742279569635736120201680578025327652173316677375075902966789013408036671602041074852868909823369148375551797300378713212571442594938989597022805445098688206568682216072387720288272283095878247957785290146790681281273576850955638528695759360983209818041494943938652949072743060752789714128763450566421883367655712421526761677055623364006284278489955223072891368206999025251869778193423373103719402155982312170583183361875474100037149041912365471245306130754048790349847005784105473726041095551226086812130514266519716750134935093928319732326685116991939595542523393127313297733728062593629784648339471013843127550177062469802491834641184920582113867474760834278497810687460357713589417147703361782476974622398208827135079491582427308489482211251685183461523006370862934125128775350975413403795304115174794035947527320233567216100122081378080787558539014213941697846011067179174702643920155256188741343602606439137420285073323936648370757499819774084401158756744193121790860566453630060944000715152931434429211763206186725728351886181465752269431789690498614741252814720210801269450505772915582121874934180233316000100230318759913246570874746680256804211803653175775097721188010372541009288840065371393607247116783022237911122724879114370644949169687785903894003793593181530151713192151727937081622873628516228018915033072668332771956618604509084241301919104148260727430049697280816061678488325595201616698369764981256237540655343017392115696279445363007395840259224834957626075143623150703957420705948730015421076853662186299828604049079804545911527585259399210518659059502557641346000520388007711889816275487247234438183249838236121782030392398843138774550634295080621544903795510146764731460551643612082917318893189403037776918973108591060127822113212079425039940587612425645763527560116319464248370028315366030499027434351608629918244899414115227403861861980155048991576226405400127609180633496452146737032347036034432074911790337111917613086715189692300987122766837502029458003098515432940342477711517525407821562923398055177743484801270510194545072047220841800432550987286991997404908039243490707766010223309451381042697538646334185722125080924966615634329825085842706576431821288382160644633128298635522909759899167470451329875976638212511092093808286489879597464796827168072943700961779634696559483296150535356945224058655406046328583041357866912138875803945341771785110995487416437211739230158781621464904035162146289728604645147159501208517270518378421835093789440074404127594116810831829818681807652234935240278809884755409847901982795908322585907462132147458869583179226725786579820119970096043040863536917449434139327257319523381158160174805199535624200095872862852122730448581072111815527962667986085156798433765170283351704133595034958611027866731485479363478264402203828138773452783011379611989188716978241873585588006891116267273598840219155249030444386939599790151448796252431651928173111196863211914915169820947430447958112861767324916694692207500182361490038620507321168138089832570470696599117641597588861418602166368722114424509868101531403717961265510755271078375977109551669890713982815204050375088977208521122962704329396020781331198051561890104976784133990372591182215689504669594256709160501298750172306869970432790554110023728978488924253297581123776574862901882194421274354733112114360499841677837706415155678602356111994531149315275134535846236409353146188543038043704012342893989489877730308378214194937698065150483965542407672855832643527859120475831100703992998035709664802994699787371540457697454867046541976764136491113003051906267259561333388655749671949478843942314767640390002347774885822999164364040117649279813105807410391699772468929633503465840046896620883324168589801716201409428462507287322323088476238605523867302898278035523464915379673457124751824845771576479306139744545016233836392336850395199226114212574270346271714171617241693811700371624325926029416216601766050265835919705016854288054423974023976813572823231229661977335896047246949688413443862998928698337176057896431344301746046099923840449420253423342874455354399369185900993077023770677481349461826887447896874382880688708968436483233790156995594744839323890459658144426813903541728075728119910801812055607138468810819918772592834512613106233969646035480016176906766464848767204359939511518066050212988981589383907031221152182135367350865981772494327551464717173514716734247674463408183538824105540189819570671266046386279996319959859958850641199453411920881936609920655831647982700146765705955994321370313190438596630680473510584697225951871892746927172527941749315700464824382606534961812450468227506315058733592534926155170438965219662684322363939890891626930690814314942838198931702695060631934897826459773196600977254434493512854308558692418975009626463506984963666527699260292191945091396619697028621802100732341992095639439742226751890873742328951522919565646082826774431772836208959992818928792486753855141530811791887414046474595163556354785015812923770184837325443365334226280201701642400514368127576797836447389801674381347162)
            else
              if y<43 then
                (1373163111588000004049909523925576995768150442250301725516935739941752405908282573664309582842052685107959085752243126475978300796952539384157865698369619880722713421024042032499552888241989824205920598834050339270443838909864221354736502406973380745020007455388271696115684462433916559186770746620684955773423335260783437739502207871878945485899138939304378243909814578577408, 35003237888635075903544067311211106069344369590633234396927138288590735146650706518131951741311358129160514102044393935474148357965110269122249718424627582749615643301816192467959538497594888076415470576436765650934633464125362894860517624540186456201690158540590727751822114719201101649067661658703031030016166476315674214657464496978528433052125978075374893815748672202452767109708355656106615361866114738549733645914909286311583175511909826507379370070856583744541469111626958379467140201182859396619672604068976059196914149078409968559158958367842568493036981123793157390376143484737913012853435126044941515682794057683368601787200017717882958692779343107132393999895800628624873034261688884841234551252111016420153747245367903261069873217905190510285422284666466438485270403383912880976901876192245733162648005011471030962220851760360917017044851048475460154773747102691209877166091460496651363537366759006883907454860465136266160544194008717732745511377796925000454609697486737451606970468324168756086282486229162166715381462533053526412500271564313174611555218782990890491063330236869492571128909626147809695789295060481404761443947519368910432430182198306016520058467387562624369140186067880341955189489443783382463242086851737831987713144114824245043119355132462238147352206926875933853415577950948064144486058570434468877640862450040853026227909590668611248395964903691113308160043632650175968003125164600678572432668799051331960904461732163950609219031257273025505667187590536514290968464725814679105764223926344433439745921791424983809045720214821399965820599471562797372977848163149106769028964766379129520333413528326852899511526573880220770497098695894900770627063999434059644395216287581892922072583204040264321188579580056732704310388954976898771001592525063706299737733380685362730672792688288915444570628642066438270947465224310509760365819079854126096964391671733749500823949362017717028333726697582333797867573061345931796976416863082093719376533921634699623060472259356509325177941550215303006570120157225889689266677237794738068634027893420608693930131787629684256341218245669910334638796513972882437470763455325105919808040796316695672630466033224428657892355909084065982538641040231363238866941321411089770468550511687656442014524654815179598321484699884524407563365648653773327543940172334358115520527753625122072288929383568904254642696243245386883879584039396331762582108981145411246254800348859763373704539808791678103468528187027902898540947817800303141912005392998943371129872034794633674223992099365523668275997706439832677179626289854631408305527006647147092678597638457080737987668608558198499059309982521043982937773166987675215701571623144767670558201837716955552964817174357573589909587013249472324245397159442851346763812203067567744100690125774728609400367914354770122005106288051557276023343669358824544256032174973194738751423511476645648177167709364555551325711032081670190386216067248989265271878346605647333382283173712843851348798274397166488176481009053905652335502672070714805225058234542596890210221889461614098786083872186632313306296380669513160292992592080529879956919097614669491093103562141677158923199964717945589748672962746071688730408763581514210183948505931691707777806536734503542075347953121406048289387192680928235523381266038732622359544331990751435467228735243058751526333014283379249166121139065867916719992725713901035591109107175357803564454453059722368159489691931431561073771563495887971033689918763116820208423502053887577439942053091507984072387970980151134102698580043024676798298826958710091136959502850208017817714139200038555111201831713433026378599513516489387231843194265870175386613835547732107184599682506334501146864809089249332170087049535772637240931154398762706855628601008111241647817607086605299773828552806934726482720756559862061248203244059746134863870940241291305113521891342715069688766403534820753575439989939392881932602817261526383522604035639638036782049467318985180584788346533363270194553061169963273468082995986709489777204451757943852446635537080812741252466310719625605706363832476530159538513947813334669056724028582337726027538328042160574179576445566885934530280156656088257118753052426338585523894039142868197493811303068236864281457496887862955916726689467172411573130383049725981083517856425610246242527508752460163837267464027493382724022323581067695013608344218068068848535403810099952045478964549789427933786330641993567465088447265982808388258295147392559903188795779957304679421039498431097251393406414676406812546431554486183702310082023310089481234389777729498054508047201309489761404452539321796184944388903556472629272313528222879949338384640840915425819577734946254603181288142062586584568847881279444147996588455685282028372653718893824645214101080634274938670316376727086092311023148644159826360079419271769828675198300432464370704674053247437543338975084716115629257033817587088771811260594896004849140645634665824388497784206)
              else
                (156110575899846952007462279085351026772717086785090131906508055482296406491479308243377383251106193096854718148404972617961407088576192880076817768068289086722484541888206423679704092827042992473553760470139417264098244716392609541340891370844185096563229129536443220420490728258549193895491908596535890900228705375063511621613493785624453453627809234538407526400, 63905878934589586073450098302513070241353669834599565049065543319615679204120385978354881487629216299556270891313548179771148867466758214224026140217656621095558446971581025617478440481308027503273521430674576125753394130354250650300359360438196261400185656202044203384859629955992374009669555785620011198196815949728689013322078937922176176346472790095220997378920911861633548722535871653458380228590131589126490847984511037530206536563592557210466714463089462295782014694599562672612209338381100738155018929983579910179896440541349268082110961827835424121668339276331380924363090419735898248416229935592694337758516809390137427180237568311605358304277169735514773566053262901023417202850755721291297044940601076616876638214031231696429924489201152767600946872959157810195879630604113741905943733526786907875665483624152635354675324154004126696384620761251312838937853745840828797544880021075407555071677056708258039387128939738604822238174362847529014173817896967653745481083154141645100872826551670427407735279734617373866396459296272458551179512059247572317336810132503822103070201351101466551236607092937021252667163773057506644586734486835712499204625744371523062608111190822969728297359817284993461902967973171969863857140680538602478233376852144159023160090176818315853491530354129320878468890550340191901155348581134922517215947758879399654725811830117598779697448839250120434605399375953508826277729445367471432164316869314864844240339419044876908736302346207731602526608055507097434035568618559643184058307533854836468750172104571704389641358662915416806944601212426788119684820266164092407088781142532957008721285433341072498125595984922764901825475588326068733910847829753011725475113139576032409906432848779047164636005900197428622908736895837801872360120069946474494511070565484068908053209197427746056145216483492777042699682390429385562462868516763854940696768376654367309223777784148682604550476855705543389136398418042627018742798494718825965522389906002944451289779697196961041154669300675682127633298062123443411364573450378433864950440437033215008830851902715070836750782766961151465011026304926822301607367854193825063487065217759796849692402872277576817508873257147960482472808148836595263884925293494191277187778759462831001542798420613985197174006470116018408554994583254186630443052378824914932185072638848318763390711194431969629135487643026348528122401046291005290239241006400247680141790270927077078420364615099916943519912189187047074875860052194855815670397163973311452222549226601276603403102555213196310922851725753549177674744973208665024390151280564286971310105293673045973691349951909130571874282769376555421537394639462224438581367568952207107352179218511386601275095542190832299554680295626806209433023974718369796529161231288893621983119575980759115973051024798977743635277301276809750811876999415337932984646321896459079931587833937494074425494909959852776740115452900825384030652050094058698491701924600860618293774934359411586657049335228747765369603182939191010014880041234514255921791019273078665683413060751957408204492150264133284109264698535655548401301642679870926600418999838410936982820663688537853159744227880825354348679283339888413039172208761008818460268351744231884711535956992995380521644352629176236746526610153219094225741524013864513199974414858719549386547541286779467895651881021045480458682373814567695121958364958967957767139981058284812870742507867757472838648775541826182014143312763186465496567899320049996590134408875541911939739142099285345938447561629530059645396191925203037901622527299150906554194399605441646861157836249063799562740047909576246437235509147271178960111536577642301376172773724846495044378093424589256973340179649236998297963306714786813754187501785150981440782442954791128031157722796529678645380982135908033306806337372977845763607953525625682008892400622442330288825379552710336962865648620686490496663534395875107451859209751744625844334957747480957910828526270620809806661548935733436686493042878641605155922368972583451034938706543415526439683685007169352170363543414885900822954058421831126094228181909804738865230842778298899845812247575221093373592687617462188580190872420341951516540129122173455353582032500835819430785519052334959974449664055130789341256480010466907987697409487877298720852769258023941543277181460389767723020376714866279713505771105055098879969990177429137346919456834534904196079225477367672889167018412460129741879922488391829359964830943132678468456655548108938484297506442397299517823305511849179424590894085583290258544506153555271972162638207671025520694218)
      else
        if y<48 then
          if y<46 then
            if y<45 then
              (16271935772244036546160381930457475364365638715263962357597206435875071209117581502980506149813424821527810697465908587258684188850189434642202112557392281220907301555080065313159661930652641989119524165344361840168796327287023970629472888388861613638903852096233207319117193404365199017873245553898005818782662974574110312107127552200477206748725248, 86075927521262406999854841470067509370325054783024320974097306888902022442354268820335842690117735573232119387327705558991006769703534951855911889527557217603357358854605997792355647408862569502519126586845455651083655734642117108746384671422010907394981617913679804337975809148977101207228560718615477440072787283463977120252429821424642421469985899137680592032182657404707070517329303300403990575443221367966368899002708914353251285090767525173357698931137431138428466871348876583048883279012951422824509914181209120142616257300024636695449183558976034914619741430693878417042149492753777749886998128591397171703627139214027329925043476785899362670542532465219136813832632764876165887268095376365429464923743585114822565338378035902844300889333314324899486643395737452782377128764964948948494995671159480391865471302709707955492529960083968941137800112674194748295112748931283849335904749310102896431908453518128602057462122891967362413378035156557715078754011931784700143353667633070866961314248706354467425823708103344698265810582568312412232920113642091992176963436731594654454641667985464372155973529638030091283972182612321602802307646760250137385502361166132949723619490173849714252842407998682974210064834098050339870850402835166512541884008371906228638185418175556357680941334451464981846546974483730790070596323409437026639259013229339700515883942017476323164982873582461469443444412435659596480768058735105801941258443423718770267271268677455979790816177426211708902507684502563098678130760830352191424471648621469232752014338568867895631648659838790924299565187400586847222636074877858884842685130084885403100145310582261328875892708963967003226866872029058019932740908201646408305961379933643030077513420414544073693658639686920356052413065719549140673549151490131019690525433351260128798834748977451070570743665361283255499848621622234562162803531987834276983731507622420471709460680989548489806516458374087407457992969508505964015267824931621032623071793471433656185068857260689717254760882088123907473800568528718569068101396450531371419545845725389428746948508980410067601337205689032867278896249265286587467036853463797103574730212908363181156503512953955596950172910514723181452299224903199914813963722564103195357751563468863789536619401643562510670128271910278774555210525045240322914953127907672284794304368885369289115315431372130969764281366679064002025790029080631272891035289359306690672010602777636740560260676044577911605310629380699823822587384045869341987760456572268164151383510499180172357239427684705720147028452512831376577185237260103914195595447884491604917614415002277439275033669751478910331347420595997934865205644817430506767465984264191431436494359557125238561553835179706661311956564909566532525527891308693443829037558534224939608261053195469669227292518501487776173377050265788225112393124450358004656227661218156953124632408579672807852191433122358663259731100818843235388667862103461175888130391277955647390106625553411828957146476488467377278767042663071566366680032321000428781241645895588737762749438526514858169641595855716638230118176447428183649053500086709178210468702303154531701276812517144211567265943203124337244338869380143047171900972519758977106044065927950161159826997850436040633402943968129495239170689173902525328806229723017046707959259394846873847176758155680771600290779997633714987221845492390494761001299136864137122879686879737338260028315627145958051445963451173708786341588784116796198562393341721509658036923138358089459609950417997487191722499238644119928245985093700906208184636123549200537362669246442117352130004621144819349351672305077638982829202332103921005129313428276045959330883012436749552482121285762080508640198439188094279843381073688080693885984778356346207554534989665161106499291540329820096893875553073670627154611925073627751793674832449341165754131071240568067423095278305418624685595329463394275683085399893049236299721899105026119335675690989825579877572612547732613651961908106674162726284975987547274281415310510728465140910111098009330604937693075210855235284533685610907023973711928406794283562556171221819924476867143778899302729677520295474424714778062287666662017754996455839341634365444051818930636385971752795130387585167755278669304777293679054794336110858606459305377336183598563070384655967663701528062059965322360033709487300754226477083901501132)
            else
              (1961176736709701894740384530848591435813526519847426375231595492080140330190458675846040157753746488686159853372490683382050621444476867199098996125425723391812979910599262739846232883826397856668717509763765427893399989909790305305541959378215142009149894148264242963833466167151306028409304297811330713256655729874039092800260503896064, 667910864020676464748321036973373342507652776565372393368951085960945313240959086298814346769836386400708676491288071678166125718663303707025284159614291174907730550358669451334397091422033314588219727558288093443963746457156509467096362198390369606876729093653083023632180867809860760740302496485727285998948178735884279346223132994958857621668532017652519991804660452041121056094971365913262201362643237666425638320928495661467342146650602749410998100464752493320317458039232776427986514642029882516666743597656297829360252871660609240202906090932447423273753508800357728537243612993655297140583668226787276625236863791758599496338454626842110411902617124832122764988483468259177825216934098978702145343976837918583622552811461961589555718387269682875438799638486638879237487376614515588504269882530871205789712921276115079719362398787945973698713404391082746658149112617482192009309258997681540908896309819368831601060542636827991551408757406936881593077507064540008017608178664496064596475060047352362175332498673069458958625378742553613775939505323815246476074976131391162602295293869356616023357521149082905780180196013487261177006031297878829359242015030693224819587086873318904707063622821980067233267066864987982173294936765016665798509585989300706151371462383167451318299459758592840563576428579156927113848716911306501550737132044423589701856511985731887791692514846118625355311326709781840298437876955601672769786058855586522383597756432311555100638544885566583845018831248145582100602992943992974692875249057598037316814012451366078477833518219929618941589858453949849028813371968304676924447726802121598024074908466771063456956943800356236782406841796526211425535156435392812545251999041139536856785054097093000931343865563206721083397452953909264956779010071955924706824349773312848946883330951404084205009863176110758306126653694457408584092179513545103450161949830137936842024733817768243583294188105922610198442016033022511372678436482343726316343369022886664371596432724876158355219323189450856559562899541953287944503930282360877440507410624101736116479455802987151409465241593073391814792060381786446622136712613730200894624742474776615408653779696428462168994214703559622065907064881249848333584737992600709000551762198222766935141501016585312160057375478123078580457398108403438247129969397481703864007500236801931260010781808207632307290206178190832564907431150682498619926663579337639280051204547296340519819805039749186333555566440405915319465434634717884723828174165461075974940363161768144617295076863187682996944476959717591643163048764896072022169152949217482499044623016411960368985540596632027382172058861292265092167180254688998635401107101575409574598217146821511618713373783270375091723252779510137380374998055926884779578033579680934899534844224377918280188986403153807285198284294208817550983347833473213364368917928958134419515685797182756556274818683902554231822156510980793365745826296986783530238263906495118623310094209606729670330032253001854888813023529047819086775132811027377139203028984832996458861824477777010997166291061013610833131542325799319264333669787428331095936929604049943649689526211757681050321407348608390978318550932254742235707983605290464841177050158649569681407715622936437446967063071240024688172198971224411837343834915002200400861539079721004810886475847857099960223498738580925662672919115417916986231175056378200686100497953735502079355711773118444551781469325841178368154018806161403217763189515024051833928229214939777441251326517852250657744805782296010990859948191418787316894904426416253590992648702518929056838069565771075583391052273672675533672481166215021846181788104840884402473867879465795175543248510644054447663580358054901385717892585886369783051824246399664547164621603083338183012559697903965677047592956860040673034275534638128470666423571578071780304353710053457313934256227368972398149348065145867229572042561375996520027071356024303498083840173870671368600719458994985065592805818454292615736531480953650486259048293339349321530324094329225103349069364600201824799367789341936071429430007970719818656441989213)
          else
            if y<47 then
              (216634929063486933945126377161326976127666774160465639754927305822217668403604694893691891320373068200985907085602567457399203316280036263840196182619018746328293344259705381329429161178831676751139223526981124010817928082064607029719888870459402563096558885875466984152696308969590757340195988174940287573364649388778192896, 5705276440844487594271831499501357239887199788223638371998115694660850044086882815136696735005274487069236806910145479385224703005065127654271295761196252404112246123279080834098341679246012428331008473215293007538429375299678613898655015510028363133929682230865139293329818448701617441563950533714079717073431416353456734999928286836143274078493389901455724763681079724567425597698366536988844510588895284328538509495438351900648080356367803246509133354984323108840230058695097081821600633488098061344641169426220841678838775433698603960625687861665876658265020200040055492487262877212783765335071770210548450283110251449604052336667764476077092562846140310113423436251039139732993256694731585391190507658660807026582985674290698283384858345847303205484495150321359657128575860223792603845756752278394880588206031512443815117191503010847952197973617516948115938529331672972568657669516190772426821831169293748129547244244838918433678586514251287669906480390309595843431551130389314879228269013837140583426160206193831049596051411708871678956647222771665862039971097002108742364019851620711419831425126676114654791488911851058441962275948889034376602964730636952700180311585136259388532772336413474597083458405841680907653682631518493355540702595311491681828064179270717455432446754384493352312206418289247437973125702523117063799803968974370234977370845763506171380962240033912445559577122721646891235612661012947893442041368014680072956768005948118873520005228888425283432556334616853900602301060043861952430822119634302492276364247730748195632136638087019230908207633578144832419895853232530494176515828499851753172029887366890683129706359730364624600307056967269958292406993072404265424064789129701687923564437543475093374983937687486048177049082069101473128961730509103092531503223558952524796144439484548893212242522445842803892065075253538312561414296272774496472200491046343657450400664746238462921355758557077759160391785145353106036604231497431679002441772225743333220194697299144559923952123522910508742933268211537206356382206150273719330164354645032208388109028760575513160374585231730291553529664706943819930093449881257070672723206852750673069203275976916237335161799933154002131800279800564173594155432071111034371982072286992162165478640343537242753640545216202770169873763037480099002439408911278802640154056954096459183325688359512563555971843820038866980203662558714163822590482572543730311951687781117507151058758305299105140065833486691478582124706823961029160952814325547884049802301604220288391490858328168007799160071082775773825629258148627949881783313012211550636970449765774482742546591419548930919324274507860995588613948627066615507137591071379764391474234497151629238381268988583637957068940877511897280153784100116201420404929666164354507148552313079104451577129251877690556331696404345734654507300865466001602466397900826813412415138311530191328028827031310325608481538063713431816046763655282616428157862038012691605745098211705205699365874783703032582351593450496452916226907496685186224815368030477933853689408454942186841392109647648886872559336402754434748599459635876702907582393350630852722158034056885315760733001035645397062459072966468933498650001769367783599782893840165511010178669469403200938279958683074353930479773482089866899927561921401031624951071595484153757286563394489396765727480025432828680350311577792858550978293873728826481463399348894112644474164289066336880330551275837486592837561386070950146903383401305565876840674120820388675215073889614868981991059269790729175492136570138802186296900356469410660389113506691687717551558300454236889210347860618814602814170726247375171444232271313834788525702765272344011933741719318698112081461011691524505262695313838507590058196723590625905556460230365038525633398197432860420697009649155102153147327978857842472480293934989350390275339121511615107549908780248632895637727524308949061283419714337044298333395154126288340856)
            else
              (23898227870099531947173839682589973488386521131104861385715127032687947418266917370048361086344686638731740311029968370453466065503580312464396691840017353089816186012637591707825931406392847975861006218145202262176791867279283912927703183181832214994184503306843149323014924864385947325834461966929313541783552, 1373581777432956389332981808571961094773173791082881148055007899094654230365680104883433876882888546490163300744301595562889992484274943488779866207749475329276224183268352523230056035049576395984756611301363826267548229494083197117397466399910144049702429163764866992808750278285380583440851490081314335489056412311378109059941581699509713029148550736256004365154419281022746735042644582239236589639830427227468349317879859336848974815326544420622304896229741498946209436571511447884542175120536118913595062262483000179231131075580989629439186867697440885628248671188222968475204942233211665768948282285556344664550226344811032510492710496746702312959968060569082082254316283279531664521595923983578515659730236632859097163725008243858551171797607572838729699616245459135240744843293407436318703813217492955064713584946138346540747258133413001193398143442333888806462188518283366676440087910215817775488583432270521791593102211320111923869779956263101499438484687137855685152314013204995607494972502308274656433435191664511631710606180491320490208683462245864466019480476704055735092401148580407455173899163984166790537973306109171243087428046552086466979398093024166341479305745072168455798705093521675417463213245922398480788791407609495797852932774740744372317773752201777110726693832190973750213741552121974478586706206940333436181505370794524283039976579722500452630465768083771987426769425439563344604630913759132386892904501502449257436980130549340719628866203922793399161807875570335014864231393672677446382948640594623596378837045495216777576825098147736559646522252327289586385645535883306329059597614094667939713917133426288454441980337746587944261179426634878538037229646018974006280595568799865868129626937220397756748372440448455808029014807547593497066412689180299327084579115972303011149474405497395396729787231676099735759927886864896931739983850058469109891727884343543723210417827966833940831403964808746181016154641883071861254269632141851346960221297664763097616065444924456443709510020636028812488527182751310922047151810577635909173323813318046536834615536519057069825711803682145286365018656490257095219004510562270188394683441291759051980702818515399596570195881779246337069121445573917153760523138186905599238698785027842243081945972010461017476581677793038037300340037283458475134163726800954566856947689168738470826125236569126148260053671614675116281462108608341423929729186025693858663551344578030538390360000638520614411605621013532876171887214649262420034793546268794740231682654188947600829729757336170008648357675810440398365657530896442709479041162158742963614383047728668790180362213737162191309256746828800857823012063997724488360671926231433041318853306451273884055240074925017904771207346030401322078575851369434350340233252699365236916509597481908511194150770209476929104893665237465917046653822984128037529144619713546573074061730525950491123147471062659071415736019450853318075223361755987384696292180776424745143287420445772332964165304840873633805095542570935212916299537184824900803884852041726303106047059723280533119909509472390990519084970683066873040420003174113104781222073502432275870159644452376279440499123866805177428513873419524469744550212766974452861337383940390376863651995518987268567553744310713751971293267369856398700594675127936314592126484495995916234997676822433467601750514958179794875409465880610819768109945804535363263105277940207209622908726259145625038015057074607997198046492952703363796139637575224832306468051806754899290641485982240419555069730307241710898478628064319513365214471098123018846962231216561454457451170515098942928040418674631096280470131431804502480252)
        else
          if y<50 then
            if y<49 then
              (2880413113534541812548534195141460465160027599287686046972948053707408546882599766073103263721781764570433978309914157308463231188585264486783547618094923206514955849525311044889698872553246416287949550741335138358874054488668903652826764347750320074730242224442258691962471482998761427206165102592, 2507171780971732190089518957185516673788227614963327263661689571973380730919770233271127680685613520287387682134603703306584960437351117047812029620063155799743371219405901478682165343917951286610997052691433346942358113801710189608530595589215945447542471519467673093994623674575263343409462567381966364101002987744127261133167505804654501959955692959692761772838469884824768457983397349105182279396245090247034360594015772549214436457975299303083424360809166436973104851360510870245317338081129049099682109022586946791561454727429316428574879403631865878983927319187315050713949916108956679354780519870292005712516542769505576558992476561959800189848340033942478787418661798669955527176898799305185295117924007842689637687171113547060881851496224193591600747866696993197512595456239946468857478429898411001209368915152908595005444737726296401807991809330598372024477346353415440620843177056026937849187061651497551623455365264909594849543555007635107687533736581181474389583159264969649243121608719908495230102143031835146934845292148556634143408046591170717561473001826406734494451845972463584390682463274046969612711865196535710258359039300925929348261943250343289594459085445998428687991211537636406269839899964698469711304712299805574086009955128841707206383016448954695513933666992433211346835142858453621748582161435906863131400914793805480347787582400136289782162243256855368120854898930101239683780969728053855544897571357603634213722027323220600308797518790812896678479207990784163827392918955704510781305553680249754002900076159410966398349917193007608797440723859813258970516969186037196184405281098228021838364002722181754668850708841900280307457100578728986357750626622517223962425693412646844171352332680139674454154289821608683359978532944757633347279583368190867497904979413775996742823634469402876013538543754870177664338951953209241269667020529212653171857533896037869208723693225405378266379488102257649368087316160041405625846414474938173754825841845457370190961038403493808624822098580100026291384724348601827661863563399190196641094494603136101672143087970935364014750979476589421326365883834647705935668201539021237087221612889270840293794727303961937334599450518338953721043398598772286992137605144772590918435490818028123911548931933838514829354772866872539303347838896831561302780247138474734948162561790629588199190009774826205628362554187839097156632346574279659561855337119871224702037612825603515936653658400172182240381139530714760322890777109934611416334371932520017121578671292472243142724406647548123438957230138983230163109566756780912160783008609516313608108237510852486376572012180951489239524549705129570746473789935666166912198551996229497054291470529149640354430169262084271110462560674665362921575855858240151196356259490069837654756820497963675481459366268033816133281076928937381144284879364964038509759272760559298699280323064598887902051766260312433040639774956255433304406331367960953301360490839950381191587881894887468793027902555245468900032727818688659176314240279496050213031519449820356204357329243139886480140758932478345722881864356476967248742297733893879046302781046719073803908589391929723900428517950934186661277296658144540275652424692241395571761859482239489301906903746302970196740851477365489840032644129530345696551036022073955499468353852253785924680034382904384701014745808915583329927128598117328412111571978662350027709962564527651608243100265226413750198461675877502234433602157035873736176)
            else
              (290289662026072376409942186763258322371001771028051982699535077654679035132897672007442203087819689554212501128514308363063952426775432936428070521727940707406953532457588771673755528895861788378071023556876519326954410717252596008693440303978975086742895381700084470561264412293201920, 1093911201528050034701784887953013886942518563415805373196322254250826713045788599795082702414669790963307569002254131229911503446023414712563772054451760866567116823062035074531690729823859904786360461064903193889728279437501500493642098874113464127425581458351116405852666038794411344040611523660410843221358256346890059913665179865558502212882601470600274799453790793642002370705537562836825675870800550124772640214469294404526430408503571695039944181741485221883858971517851497960499477623104932594731566501613581312415698317741204184410320240032359709062613160948933166337617933367696957023748274109618000712720706065146109003711378468611583123467843505970669810736283071243132897475027286880168078639203908690979657176700934914543631073955626361173465771050385450614736979497727153959239979769552256963580965486491540150521340823450300670926848715193572197834324473468385642255305371393206839279071527012914490944261914156125257140016985996754728922033204118359979039560096182524349374119948905742349548714859676544445712446546217265725161876151833344342428050920013016653823884112067702884776092074287476826324724213084827015242072249356991757542260649474999200612580027898458359806571891571362966453933848089275394919165588368024375591420564165449059182815276592377014237326830474333096629036230477758041503393108774090196986551181527802886210704711894068563144291455827101158183978408900913933972131678394724729895067508171013541002752106277685624822642736331105630152992596753636215674460195871041618525376033766239658804689811646584963710475547386568518993836735285471873274685329915575167784158284876777115500170365436996195189498471543064199344733863477303055452663970524378334351658449480674542439779939242842288087169562021635739361294758752163423612013055961495666570879689391627408622560007007705105899892770540474142768178944354399143595007245815144619851876182279439542044951690792647797790042543449963928705016240463434330576649148000749218731885710348313526265832619951024099515534908502680478591688660640837218977572365170275474883692316939467641193435578650336041422304826711403478421509823655489379919296962204527894352653156245263871139899410328947421946335180038359585710169102246406344188738662458450146111403911750716601521615878778923960914817820346553661394857384071943646126478156391338119485148483878498409856599807992926266208761568726166472590548386625266468709946950110967555672506437492820767595464304727517276183256277446587875667259253846490531573425398709334324741148207729646828322608931209998231778005877193324605563043269482235134148801584327980370516350311085859556295424786299454826198580311578764071388210416489101818354324184209083023793468325305731540774012376354522101550091886152733821344991143786532024003394244232743458345978616478938006026372096151307558151799723014113658020676620269987905560478831998896911717673256771224881755323027468421092214540531984477546345727059623686317966575990536017997813155437923956959246688865892549609995075421945298350525214487270158787281098890255365234568516350651258555940609028385443032554723240913981398634780502109391535787801219817293515733419357167680028672597196712558720766635126416761686480)
          else
            if y<51 then
              (36155373692984157233163570825256752457620594163639953053986274969310172652006931451114199063708870670992541677548321076671035404853879193757206122489386422031875009692995001363651317398314687271299462908410551456081687481463063596125919671519374100510079986636323543187456, 292241608896176472756647181404154604174527031818655954067223963496619802008400325717620623937475907226797841433400592150125953681154785373874379505875820015252763805785927441800960895437097663445282935802995590740661841259597454213922974495756639920171206216846401851167903827372243698150664992423535610863239617776595402093857927989978013236053336386607920074969818794451128551990978556254062526823995680785985453424797338775685922351964214798560223676679745310957605932691147206878904197861462852956493524100957979711304986680092559645880443667940484273841899081884009187516492826872701403412686516484387597763463607930680009326357331680173354962792891698920670551376286137363730439395672711758964414771549602268693478526563522098940236084067908763080275671762073198053645370754844151676063921629054645360787405273993038433607843293249775152649796706673234188893900810958799295626396874537512795577577537964556534961589965505281002649034411131462650252392820233632951173058769214226821791280474201885291687296406565742931677754641115073132037756734802878426462482974580364742136619102789970148438558040864195466791963771083777757397942838038336428571857994253905291444867117022184882674348627231079898119769039852021308506446032615687004474201816004191361603953536020230192476162206668019528068081648979569537989714374871567528792594835445308114182481807587387913791311605505607782481913857350629790416803261713661286936473469138631050425787495308414076434644467014607667056228758946600245891552593435573035719111251175473609943347497909808303838913799435708433599106691242596692461148966647279222391625319007298617468777231903622046454560777954850281587281519573449124158792023524835832522148496241181258345666592755634304164021626821617173558256968393599976377018234709341927224982545171942313818951378467496559617136445257825855412747237246944691740464163272627739656517103212546883165494249576286825559772401672770274226676307184777496760247458454653294145498806207965211341032199241438794818025782094173496558531970149278941647861028128553151725865867612564171440239495245664948075541790421842830895779258132059905208252680127445508871348662579127825092146720404360899891756391597725738298194294072362084330089611668643838510627787729317854899226946171970057120846815339855910302583486631157776185724948523432953620441883078836335615819496319720998184920262637118253420815233595425327656266113045997817069787996165382069649337312531936330182152729471474013550983956047272801976794948704067873047215418830673705332169582127191289622962580886416329166882451149865994928320732670178021909662882498800470366609548645808980680057492432069265367314991340931111482446876164381475285132512803312991803990977569082091866238015623265267378024461987879319863068774330847212541294926068607943609962599487726701160338488494445360778071474567735402172680850992153788519727732816338587001536884999456034316766734534205768488333121770880512960019071594778511979045669535897359148484080123524342181753210010426022892534766597067845651641804)
            else
              if y<52 then
                (3509788983892395419398090314523385363187031190266784558599131601385065425630297589131614246004043958525958092733780795724731055769676612988746837487850619976507965506193779625558455185679970895856450830343675385930626306611729004250852023687008942815148113920, 83727854356502329080945311643589974495114947094819874278804692383356456196400061824032110330725957243562580120694200482327385773472022004827155310210392240842652124649263515611909595774863285763474711068818443183550496691927687948309720579753394587870185206704975809761251926444477253436579129655145667217554071873135673033401626265906393217548823038363572954219512645524353510625985839041716501078724660053109364314571810948886800849096976366723034942005654370282498963234416107772166639959176960537323088080412039810667735738359675754317349989020025141177929788320442412265234580566937268986177884564688532006455698652850558272197462405215534039964550274898941106977090517934219469614419395686336667970152692474734265172858516635543153548080514138010338946090513173929356787286281932058231240126315424441362787563014839578386914042986522999937945041408656499218868768632223376889220970084376471002421776325852281428196567146367181824195831489120106841559757163761550247118262179564707129598272617578413218483340875728607548865491504937070045496158750153449959038546540444719684261665851222380287667588074580576592297045558415278810356979723854504659789172486049962005897808165904193763096074346751175553803235158221267499096374459862286922416984389425751006369889140876903623901357798658989466338558881060604180162860843024181434067011111926696294280599624231196156310826926277087233495048989369304392698234747442139588111990425436229220477438398452681168726387631194679039607811317645153837234661923902012207657290507557570033297830773473755971923575784953288061574466996375612531832750990658064584922337560794862025015426097028888958303301806797641002195346736728115219530313116796680097400985622398088815414878367178800078126061152088988737914561646500861121476097073495150278035687118762437311738157959127075250255452220250105659680771850795315988620095584366417104054117731113686636735134719655767015111787260160577651923992221060017223180307944666338934326224151024395420671952477054810132064742127567560963935370048037328653735260094970447038988840372046876086686068769591303028407165425443799635761793041139508644473847428517201797023927784151323751348506189248810670113508260407986417128782082953102803779176823264679892706288913302462915301537033234373572949470694120017377719342553715593015679524286142642610600870345315831822497759418600647981933033909070538349672702627056823345566760080976096737598851333205563950649876945245696847770074634767508980924120838017405544571323117233440424832361620056946421414453535490435291771461678532074231153235644562490802146552224556067182869238704107935840048252850574620655111044206868761669719376525336287979682205397667855505764585322056970249640937591077093247703745961095925153421631986494860483313596171999204669223440687868)
              else
                (453427847437130929291922546442471612007986356085290462470604063464324741096071416067248291445824640218120555834143454855650297776236844161948581729763442243025583512588253021031226253340075324233028969859197251598079479388916309236053268847656960, 3151736698498235578654537606455065481850307676671242436598784703708715812106224479391621780149613995940952642930968963826585214667932769817889742443676648442737268522509384482665211636363070470787383245440541174598300852392734156120919099823778474895735827397589810667609036612376101387965093946726129979492362751801355245433083961031953922046089835960854445599255920670467601048131092977327822156333623295863387450737055934568990133404873903236794512070386769332737939683072157706764689617767586444758263463575342630704813258477893684376093473644807614662490805504522744378481179702575133521603541248564724017559263361811549098573696710134853648023051383029527424747380142135158658481975718316533575687706888630536351134147651341551776646898997539405553338787553545799251289154958146298420665424257622919527554020520189187906084349436828747962193591880493562225954911014278995331922619860450335394938100254464131730928195594688308756234887932572553915064348051959840474667810919731070232061099802885817371727833042953891036028296360933666853507996562466553359017092593226025455845008103708881924849737555567130567967927614529114827084368032939077443459422012227435567743187224188823434218053840695698541310971866492463982395044664121668120270729214925921316070334616240726218849755878567018293455733140198351520579166429380165757648686117885593633992989960929827065281545776342912766613752815073945265619876182028549944269431481801252407731018988589166300329424949962017609878410455020745634519592687913310508099371209858825386047029268485407663047434143563946451142516423570740435327114820307681662810798196780957458967096399509273801159878124017032706297510994276284289605185456894356770349424605763378625714857235368324672269994895552995696817653853084577321784843880124396872175570956028191698464046832132088877664705619777065823426420301145707616009347412059965195968891385329554497353489999400539001635105219242342947440332819302346706538820638809620450875364743079127221682562489994096784845301609662454428329251852772358812384777394855637449078496284985817377423661129440657016567216339741482827907101422843054087056487417341952284064607007916614048785508964520074111549510514136560895227081031357251157409635356917084131424492707392029624069346239501324444217983956723721936712177256833756239419728255557009140503586620566959835242775718414392424874251778458070013718229369128217219703022745084054591617161480299019296925474252965302357930809883756305847072244939247166796346783028803075973988351297686536389392649245343077645022720841173484441473875729677623113644361582415905447311041791827688369529228598090)
    else
      if y<62 then
        if y<57 then
          if y<55 then
            if y<54 then
              (37576118231191990837351273356317657479499544594156329496389727717658362584974985650578912140017871218741887213749625043953637439284803617824690527017703266304505289488585982934076206740691314599859001667626318896862374750787785195520, 29919408616012397109835931376712428079345875308426406553444445523214942919024253230372843553894361715008589050270300904572905988293723863082022405264096923043699540712716944086183150944387812216328446137690920108387046003745473647975261933191740056373616634704910843214002671059719847666613353287896916536907452801552040842436682316939446336611661764420472931846628008855620454018944751672760480139591414867371889582396349564060228202793314979621628099123510655477964225391634099643917734904289618000493407699500098957194192182681919439808999177876161601337094501324934773684669420027657838871568349902526676874149793458998731697260378160045215420748158029928172343019870794580692577936283233176188090141902405678691077353216395934697836809330512477757749359151220847581926057169471556081259207839839239387058617668271009519998285643722250855089237976039519532076558015342482851575370412263514544682381979023200932296899532393004747869998896292112668087276662700177552601187800672839717433760316214793032175029731159694715699147692634330749215866177166263942712384499582637762464037105698919916603490509996392452544789416395557625954595485909949822929854430611908805515396942518104519525209658121411373745893860751745219694557421501047241202347396709649731856100944301472939850658916496296689389294856369721993482741032184253062845462004422252345888113214726093067372118533185441454998424824555360003291501084272162252302444965211979424641746513566813398738040238902067479428592999645063430142897358368712639305250313984829273405752453810964084780162944403995466524367616761650746265566186040630967219794169708418535444117442906073961067360759715467813873407928618279707507690539259901831643015909688142698254535998042473935325319499589487964691621420460263160551203021296609764142284227311303142876127508086852167908199327738531630985197589585965007527529359950696467701178664692372458292691922761326785158636227774719612651194249928583470855352931376078666387024503932663220768572990031706991539247391510040004440317272197140686689304354168541488019196554630623022014128684014321617086119550235049245137872143273043894737073623183869887327180104474664891578034822131193871469346055622106374831818520706329694126160238853285714162773278369763253001638352881709345277461363663543580629443459448802658551909511575750716637091254834928549759890843781233755292402279430818)
            else
              (5504658504158876804833265168955324034744285284362730426596018863104533937880001033679958307404295240473910206367739409673451752653541443986552065020238778948177765412364587681846539943750627682623825940531452962391195648, 649423344286303423184082994085153877911962930868772969733313008907846126889031572327843401661365936487660187571247577151802026252227367958710624904696205331522712599817358457148223689524839983153307683896689060392889041509103230416111621494374872811104595310230195633149506032887628701552350552183238310781826230535031346973635919899821421120598131060264189457899932396541307418934099889116100538529422072722328076344220894239023871534190820128732151552033198360411182753647094968974455314856075098123333831793170413619519445629435218875792678866049125784203551167049156394280215429480026696122123346609848161655624859816244824522360404840933513310566812315099491358383561880904876935473065647017534374329427679504326122980391936081358498197470250743546111195627408682149996788522773325103457049470120613760277184735143573997448171238579225819126778163883819682874839803772391733446392999331672080468620732211193398712101184700529769040955891723285265920508933880386930441947265047666504381489976241516299541710381983264513328019543866520635538365289968118325001440259052221988897817479855045226128879598870081731552842851464384210198035003419440684394211684410120144035364079851346755647199345080752915893771931778032557309229471922267623771274800304899676076730598319936412393524393788505829953189812173222068231429977689033900568863848214965994712861592444679960427764900244142359413389951445721908464915664254751081238548849243550681233070162754409954731495627147981953064698010975386410340336399755710167732479723499886768427847487246892404477895271629361718218043231790088813154139353341019650403036733041098881611092267200375980485098669962153268106729648584110962845814456979618642533839201665232618093896242521511557091392576464876118931658922524820790574626193939331391018669112178274196926745685083028984574295007041921861953249870539800670143593152765834677601775651822566911556585920968886164883040263278650628276105707603731377473253426308011870170188221488485676363640068720058572019997521079012120696475548373870446960869980456146767911079730387808840122609204875883268723063832541755450177681218657204830130028066673788741282929599760843614670832342641251728320269066442944522775048412715271732586185854600631468526140310903355939)
          else
            if y<56 then
              (545544028610538420871435388838473809549993703697612279858077120391618020376534880697906735814876399527298974733488096377828538871624581616065293477377864493182734660612126926473587434604152514949794915680256, 52379918362055141778596348539928275950505003576003636536848658843129126136161798868257617162810754113736551508760617837607574617755289806731161041788608144756597713408452345144987887157181672972343061612422776989218424351244048244459006600357030461837746897658275211820551057678295646906136357298701491795518482206862484928128252257726190789948955727003142610579430730596316374019407046680282154872987214891509569034845227658130868848702623314339684935434270626556233032996863146656998811298313909755944030581806995807827742441929800280525960402609058968134103745545131190238681478210173817930575745374220652322500960348272236142481929269057708284290827599922581776881124173692614617931195331970995929718907112344451318218094446712101122238144364941040040144481301265001968181118645764625423347467985155114200937407632109063671965032376350419386188961470719038642679288801814262355049217129607844133623508391183412535195619065482528302808194339599145839415973104365123295459735896214953276898421526547270131428852931749499535540679603390470076930383068505782451526415766724396022323834298191483093460396500631748876505301624180406404394086864232768579284007464080709364331954323415578389020931472314959931790918182823180355376962276853079024023107842999199654516450140467431787280118305058283161944886614868908223398468710895435588829640731055352724909367112334847998880376307262519792581466580760959521021282765537112937877109646325052551063355491419550293350151395821835400207279024008585431980286069313809470939785469984579821033353612928573416633225726205523148034388569214681869111746651058164489752167206039742733825739328824196539382373709824501062245180551708785287307218961218733374543869583273437471672847478678278041698953496556376087884591006537714443620441413189316696613403226834542711089789373673454922166627020930538741156565465061755378510953351943295437598618261505728137638767396156363746245140837284773434825093215393991603726656864727672354355339774816120202576280707179070144898)
            else
              (64266749510711921824599944433216826176879338875647666615607878912462270423806225155747598260584053737480422095102140128907079693524607926502575299790048726615018565141889439826231319800393498624, 710032194835066861700240824304982780530549043393190977235122413798879900465449551101342704439760803937618199224232552655350052014421775484324536648652121513973068796095463104526677790312365824165775136792946252450454445084192251939814715378302719139663347298377348436019948516153462621876249313441758399849509449159165349041818866078984442776568424601167112886440924222901366403922954886191966257242230421465928412102162557785796681456563990492525900255184202046974639592813786256589070460947475420807843342875552345787698211463590324949461071725107389109028772199142594947610142667618765109535138588309643447179748441195027608781592640832002013646276367372447065254297972501142883992074352581632790352425705956852278191617500694087382158650674554702065973408115584051398605923210617069518835687164085997051424775692736703752983673006403581874285855376137769937058713714794481617546811126159723547972536989579981207182364726974011007481713409839726199711612740727819523730257886676739504508743904394479818114500336190091367848333935804571377719229715003131957155489611240361946151781974942978269907270694384394533528475639254019642688931733065067490124856351672634105515916518197421486948331306781637648503361757411016244510543752040584863041793566003036206915882738659762915077345174619441688241776304574006210888576294103432848181659343366323522875013119198335035033044344762504243113310313147388318465959958192353079357819652186485666398272298581774774048241134905366310952785370800327085167919776297830106464639922229398274454012482104660259966998907595292124217649017346915853946528379610870629013949296674389734773376797320187251199868759357349450763119465490197190620893546290951204580360667775661962433512068258221920881546837013235774988403847559298144966443123543714590753892785192440267830873923175919522703509535754890195720115417971357861448094428994661672435014717432495735965187)
        else
          if y<59 then
            if y<58 then
              (6787595559014782030297189310687543110717712519679684594275338036147314172346751977701216995414755797745233073602864403496210915000688157725886657262028765605307906424450408698347520, 14776014904035268039576246094604395996269907863524716118580091092304690021373761713945421167270549526982302556920782062277647515409050159975076115986196466069488198485794424586288892124234539282256758241125932327983700653332252022028821397357160800058066200811923895613386132748617371464743736624586750358906712537538382870713592186493433291106121693629166543304150360991376826558350817420631838924279710180076501612402784731036214161354512962988143630126459818905407732919619752991473984557203803044114401692421548465665663675967192806683477712808393205136584496372285932959043221180859447007620565730524253751460475494987861042850825363897125054900074221963671421400094753141573961049741103455683630698068920790631140719785781737882833770037235842438678483251103234701880676075013959992030714440079777172883333895124429293273938424738722286841645090133218534807169717591367981161819330652314788372782379158578125736159681434353291980010533121338771780464703551761512610402854656450021602123058936948613790778288693628053049053007647669107338247054773243635213903755660809259869913762347089508846497542080618601334806502535247294274096698327789444742953020526933904345798729454624565865732053861793684282542349467515598488339380726286185291764466677715271498439858375075911882801654826571037587819578519078746953559678829050077741142962383567400133511341537736716744082753673834938971296963362704775239189225579110487480466431364262971399039283813335547806416004212012107015998883829642884048756478124724934289159808830501099668106446484452344977587759553377110560633161734860082259164390403277936007740183275928853811632928922650330409985454558578145488570289557844145057161)
            else
              (741715560784468388412811177964596795198047757679383981487658052647363411084866261047939880144222034662703399355176214428781419029747331865430536629975241237397173305344, 1561574672307224826916311340394863490003841728705319943861599746800638088758590269466299057376105363098549412493251807408314329427537186225409255191200527743869042952773596095349619422553003327137217846452617220910531169547740075937254834435449102391300809815777317996837004556214486110224888487547493415956679903012937676317967110363014595335766362245259772476568982423656106165952096772702975743647794828487333816725255117614541750716294558058061529136109157182384149916074792982033816861508389808486756317408227196974370791059830950614322466910077117674903272739824822704036742045379005679774244796592853595329778562562911165680549162877439994492449026918896008151226545851000695227348908822085773439777957285608116717865303205231240331895005324066939723391503618944118385710540863575378574431184831975365151089902373347353432978689391499012605219780464110686393883122180867870417236280625630466467290611819837017085711988340864575647806690427469370437269371601159816152042594795671664350455109862825379735525717674389724898680568670756814481494253535892871411873657621224292078775493263891937794001231880653540963453662294374037877325625947843575990940466356091026169501867273523359720005958346032752486196367549672258051539325463417145412208938638988154583539483252706297365662229550268065603299116095070763912513192868165903380283750328088907008667934571088688265613165744604579040502594685656811532308250438828766056747135033747110601145957357047602045726316274679698218539408960903117086347639510368537978264353899214619844477419236457892450240152856483260084476929)
          else
            if y<60 then
              (84270935115481676621487590751659547019441998577069823585060603401124228547622550149792703031785122061101425049287713586051380073445575366563043908560617472, 92173827133417918047739859310001475482338034352536814534979937027881006047324573127671245822274254935908951058968351368181621477749349192896841526226624302300874107859787248823373234859750209736655587423323608591319231733284985489418156184108268094936809915284629937971452997321414333710372009701504778352643695209183882383449365728416276816187015463219485543923012655607996966981602121223971966084856897653814978510821951314135232005542227878136263805629462229365281798992081663643373053280572325374129944636818192113214614522079658995221422265172524681209400639362700789849854097584624139091960266770832782851530315932661346853126789316712218120687925822086458448265983532804780719433507622234017126988421214531000842154558211810112222367787418746202785956905276849502385926124981933985549621831945356949264882933975516145093592082057193499288396032501562610896785777364120746583014159206097496086424251470840792197541871846869603285874807058217533918713454932551207161400782877636827280355496208313342981715415595888537888930127051761139247148914803271914865901351752857170826422102980463377566777413372564269637718217192114131204218218052902561865793626139931291280908759918161650500733415598993865173354416821161880082707275070882235778039545696488749199300908031650917786907869450061452786516789080300702593361930477828077190054522269918434703916270893512935061493955708)
            else
              if y<61 then
                (8818352299018039914066071322869780022177161670184035565247503173949589272216336540619921374080119839498814805480256318146796602997373398024192, 42794296694225264824395707829878466458251154046928612392597949821148199020994678845628340903287520314802781385330613537699334460955020466349931798659966005374020647435407989960248071041707318301888230771466369601020841375719564066496609450397168709389708271901650849109500768793254706221687633534313610644391192253120915831267894500972499844665070331115218672168411982738736007264846245127512605958973929357540422130440956819541568025342476003072794451649773497179562873407917782132134124481186994258230577016746845669590758780993022132812422046558644891464009120217108550374649679109095582408048932678593115378692432908931091922110656972610528354406038254520466612781092522441962849075091815397066092128173929637304157601790558486859861527029202875587946703587793551321152074874545167084214941026016637476585638190519073593778382619703668746542981461831254301355417039307404435023100847101964269666206373973787410700560072970617778200191123744371599699053643129752918438110317531991895366992978542046492522495188532947171400449580197767937814862484928021685899810650390646817546977738967937327203830225211381074773632081263850519328888114309359251474386203873663611947682931379245927322447481797163313112537014295804041866959540350910462520728307029718987178803760)
              else
                (915207696030172715764880041908841293647012152659339413689896063087677190637174242671523906430934893125096631149180624888028200960, 18781858805540079194907864754355974964093327237804248233158786898213718482557236177781120007519265733147713627674235210589758913829079404754276277497997770683443964225160090875301539010091196760422424596997408289307909352249110763284493339783722211916748133490072062921723905176485610481783425632899037686606089528096863782509437477244009575498928870406671526071637774184460603566860006648694189548342172728528369392797717526265661763189741462981559050527405408901642443133952405898284616409933302372013963470390963652274999657149995675217385316602785766554097468855444289660597182787022995939079097489675622721043121065386337408183437924570033975137373336844688667689910796004597020109947419632873512229005606894570159206183836555935646235048890473546642801424864218112006039925203973447026339436279071192633517464784892422346660216567092227237593913671359082704486489887114414649560287116637826132095880798868715747298977913870518187033299742122906566834118339486111865097333429698838112894611479038358821566657976164252481716262427373952908906891213462687728278156444744528355148)
      else
        if y<66 then
          if y<64 then
            if y<63 then
              (99044907960993811847367614581031774717793891870528868408149811812652492094915857639272425127960351644529045979004928, 15694022940406633323169994886143657169415389706335851816778069170004984765542704140394132011643575914814600780705699794720666132823022282128286129640554168236442072069995248198526647454900577613718797667315945364790578267628963356733087113164604838940074784706690896450922498594261940496743973318238248875983893595135978692883138837147017645261058483768246000623374439478879255624031281998450078289927563711389456889886550526019278627021653090841060984390207414490066245249505514142089798209120077349856884574684085884596273111586990159038841878768820943245622937313612444290546517523128426956411778673226166281097300700846615085597729127152979465378757821394371069424764051390264214573745069932863108789720605995695582337317616773596098314804495807315117911480265139987787918632464449641806607793027607539160597766382890286632463206967168303282068578172624938611838176270036505172455905891594746556583069596609721868797032108104206955254557021642942469509800582283214963915424594637)
            else
              (10131479934584684777132286257147800813353369553224423251377167602958908653633128403023060588687473770496, 11631769704870583303711307745150558736382131039670094599212878971234910557362236570679629802482336103590942309875687423462104752248277175950928582253105727009658403788304203559098661101364316271711333973698298184192020239681741436090598396841327576367270485259033766926755672195580348003356787232413273005223519582471560723726178139542758727530559156157637967210731638717838586786927599620862439391663901186710049555048619754894189282725338796501352805800985543594568238996967079926347900322824576017597100202843699132098785419674092864053717418606942262099607441134109980461734114346765398973086869859989652413514877488203380278076516094763130417711982085057419575580348334834884777601659549176758698140901060030472980819098794736895343753477755908529901074897512403606026487689720202606654002296360405049220372761385238226434333494586423)
          else
            if y<65 then
              (1023507309238741148900364579058558268440374262729860813474134445819588163018755564824821760, 32053821154445291822662196167050638283103926446442089214540716554267081358891639248552135581482599423713083806332189066625397381721974937943920074817475130126077765084149247611619430002018502007519152155370125104331539583841612812134682695018470433138232553058378922235503386620835662525404887371958755150526003792539701794445927823227785802194588188954163051942061142833469918004149264730711614407463263941219901349001313940487479368910990849253486158144520634937794273681906578275952025520801790948943153448832671571247322573623954779587808353665479077634864935278785656213779867135464704801464679159859594144177699398191456510760903974979234323108672535709829885256211984270693423201094676084090661853363104441463292064511)
            else
              (116246258745560706843501987399730926605298218780702939687113070413488955588608, 175406118918164225460501209356721947351466392922889885801500522713931230019551191584473839083366176068584115613966986091704383344292129629968903356007525103246183520157561513384739344412076961616176894548526770723934450223090263835550841560959748927567007044528382341334958494180945043585202493774604239412836296252837152729825446538815492497044666107203685033652180134092112947835416016846703455409168682758076965382869315065566218928333045335679982647132937693736444883790901974062272283326658995349818984157516950555928291989545673588412693257815990240982109843370933282023601480135978078426279082805)
        else
          if y<68 then
            if y<67 then
              (8266306652254714587686320785877908559081711112464047224360271872, 147235262842575834080148360309259799634700885729085393824162373417246440892071605564611250241226439191187328875398099217430122622098308275029584411270106419560185138324691008941717337118192457857730136495045351079128474806995992856671484019399680610687318015772561933899054869337803184668025810282760420295370180328841520728995111214666443093309320857669205972584101585192331863005110399675803639425950682257740126805611212882476707708658589958418184481828262110952536611536708774051699675)
            else
              (1125380970602124604229510044412890283977364966342656, 1116998717048187115769970405984378901639906806080874683001466582506687055484875669218288696161654556190201198003996302582687403787669214066674917509197694955728952638650452040890770746293050629025716932791625927661768512714712609575811903600440909498500084643912803207772623970426802887144044453244820057481539429708399836957818386874554901240472218078000632512413594227)
          else
            if y<69 then
              (106507334158159050445439438328502812672, 1458122883914262253074298516586067864285986007973103379257196176040811976944405815748110111267594847012100032916739462095860958647764839926660423432722215725777388571112962172002219189308025271187074251576621674696261376852812590977102836604792177693408122171342278468881612)
            else
              if y<70 then
                (338961402852682235904, 212317213591419587203424640185893857016082589008403660555923562485706700175764294113431214439944845224956373626904451904767076028260605873267540505724993038637192897807574662)
              else
                (131072, 1)

def coeff : Vec3Z := packet43 35 price tax extra35 data

def passRow (y : ℕ) : Bool := lane (screen 35 extra35) 70 35 price tax coeff y
def checkAt (y : ℕ) := squareCheck (screen 35 extra35) 70 35 price tax coeff y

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
def row36_32 : segmentCheck (checkAt 36) 32 3 = true := by decide +kernel

theorem lane36 : passRow 36 = true :=
  lane_segment (@segment_join (checkAt 36) 0 32 3 (@segment_join (checkAt 36) 0 28 4 (@segment_join (checkAt 36) 0 24 4 (@segment_join (checkAt 36) 0 20 4 (@segment_join (checkAt 36) 0 16 4 (@segment_join (checkAt 36) 0 12 4 (@segment_join (checkAt 36) 0 8 4 (@segment_join (checkAt 36) 0 4 4 row36_0 row36_4) row36_8) row36_12) row36_16) row36_20) row36_24) row36_28) row36_32)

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
def row37_32 : segmentCheck (checkAt 37) 32 2 = true := by decide +kernel

theorem lane37 : passRow 37 = true :=
  lane_segment (@segment_join (checkAt 37) 0 32 2 (@segment_join (checkAt 37) 0 28 4 (@segment_join (checkAt 37) 0 24 4 (@segment_join (checkAt 37) 0 20 4 (@segment_join (checkAt 37) 0 16 4 (@segment_join (checkAt 37) 0 12 4 (@segment_join (checkAt 37) 0 8 4 (@segment_join (checkAt 37) 0 4 4 row37_0 row37_4) row37_8) row37_12) row37_16) row37_20) row37_24) row37_28) row37_32)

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
def row38_32 : segmentCheck (checkAt 38) 32 1 = true := by decide +kernel

theorem lane38 : passRow 38 = true :=
  lane_segment (@segment_join (checkAt 38) 0 32 1 (@segment_join (checkAt 38) 0 28 4 (@segment_join (checkAt 38) 0 24 4 (@segment_join (checkAt 38) 0 20 4 (@segment_join (checkAt 38) 0 16 4 (@segment_join (checkAt 38) 0 12 4 (@segment_join (checkAt 38) 0 8 4 (@segment_join (checkAt 38) 0 4 4 row38_0 row38_4) row38_8) row38_12) row38_16) row38_20) row38_24) row38_28) row38_32)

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

theorem lane39 : passRow 39 = true :=
  lane_segment (@segment_join (checkAt 39) 0 28 4 (@segment_join (checkAt 39) 0 24 4 (@segment_join (checkAt 39) 0 20 4 (@segment_join (checkAt 39) 0 16 4 (@segment_join (checkAt 39) 0 12 4 (@segment_join (checkAt 39) 0 8 4 (@segment_join (checkAt 39) 0 4 4 row39_0 row39_4) row39_8) row39_12) row39_16) row39_20) row39_24) row39_28)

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
def row40_28 : segmentCheck (checkAt 40) 28 3 = true := by decide +kernel

theorem lane40 : passRow 40 = true :=
  lane_segment (@segment_join (checkAt 40) 0 28 3 (@segment_join (checkAt 40) 0 24 4 (@segment_join (checkAt 40) 0 20 4 (@segment_join (checkAt 40) 0 16 4 (@segment_join (checkAt 40) 0 12 4 (@segment_join (checkAt 40) 0 8 4 (@segment_join (checkAt 40) 0 4 4 row40_0 row40_4) row40_8) row40_12) row40_16) row40_20) row40_24) row40_28)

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
def row41_28 : segmentCheck (checkAt 41) 28 2 = true := by decide +kernel

theorem lane41 : passRow 41 = true :=
  lane_segment (@segment_join (checkAt 41) 0 28 2 (@segment_join (checkAt 41) 0 24 4 (@segment_join (checkAt 41) 0 20 4 (@segment_join (checkAt 41) 0 16 4 (@segment_join (checkAt 41) 0 12 4 (@segment_join (checkAt 41) 0 8 4 (@segment_join (checkAt 41) 0 4 4 row41_0 row41_4) row41_8) row41_12) row41_16) row41_20) row41_24) row41_28)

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
def row42_28 : segmentCheck (checkAt 42) 28 1 = true := by decide +kernel

theorem lane42 : passRow 42 = true :=
  lane_segment (@segment_join (checkAt 42) 0 28 1 (@segment_join (checkAt 42) 0 24 4 (@segment_join (checkAt 42) 0 20 4 (@segment_join (checkAt 42) 0 16 4 (@segment_join (checkAt 42) 0 12 4 (@segment_join (checkAt 42) 0 8 4 (@segment_join (checkAt 42) 0 4 4 row42_0 row42_4) row42_8) row42_12) row42_16) row42_20) row42_24) row42_28)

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

theorem lane43 : passRow 43 = true :=
  lane_segment (@segment_join (checkAt 43) 0 24 4 (@segment_join (checkAt 43) 0 20 4 (@segment_join (checkAt 43) 0 16 4 (@segment_join (checkAt 43) 0 12 4 (@segment_join (checkAt 43) 0 8 4 (@segment_join (checkAt 43) 0 4 4 row43_0 row43_4) row43_8) row43_12) row43_16) row43_20) row43_24)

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
def row44_24 : segmentCheck (checkAt 44) 24 3 = true := by decide +kernel

theorem lane44 : passRow 44 = true :=
  lane_segment (@segment_join (checkAt 44) 0 24 3 (@segment_join (checkAt 44) 0 20 4 (@segment_join (checkAt 44) 0 16 4 (@segment_join (checkAt 44) 0 12 4 (@segment_join (checkAt 44) 0 8 4 (@segment_join (checkAt 44) 0 4 4 row44_0 row44_4) row44_8) row44_12) row44_16) row44_20) row44_24)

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
def row45_24 : segmentCheck (checkAt 45) 24 2 = true := by decide +kernel

theorem lane45 : passRow 45 = true :=
  lane_segment (@segment_join (checkAt 45) 0 24 2 (@segment_join (checkAt 45) 0 20 4 (@segment_join (checkAt 45) 0 16 4 (@segment_join (checkAt 45) 0 12 4 (@segment_join (checkAt 45) 0 8 4 (@segment_join (checkAt 45) 0 4 4 row45_0 row45_4) row45_8) row45_12) row45_16) row45_20) row45_24)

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
def row46_24 : segmentCheck (checkAt 46) 24 1 = true := by decide +kernel

theorem lane46 : passRow 46 = true :=
  lane_segment (@segment_join (checkAt 46) 0 24 1 (@segment_join (checkAt 46) 0 20 4 (@segment_join (checkAt 46) 0 16 4 (@segment_join (checkAt 46) 0 12 4 (@segment_join (checkAt 46) 0 8 4 (@segment_join (checkAt 46) 0 4 4 row46_0 row46_4) row46_8) row46_12) row46_16) row46_20) row46_24)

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

theorem lane47 : passRow 47 = true :=
  lane_segment (@segment_join (checkAt 47) 0 20 4 (@segment_join (checkAt 47) 0 16 4 (@segment_join (checkAt 47) 0 12 4 (@segment_join (checkAt 47) 0 8 4 (@segment_join (checkAt 47) 0 4 4 row47_0 row47_4) row47_8) row47_12) row47_16) row47_20)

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
def row48_20 : segmentCheck (checkAt 48) 20 3 = true := by decide +kernel

theorem lane48 : passRow 48 = true :=
  lane_segment (@segment_join (checkAt 48) 0 20 3 (@segment_join (checkAt 48) 0 16 4 (@segment_join (checkAt 48) 0 12 4 (@segment_join (checkAt 48) 0 8 4 (@segment_join (checkAt 48) 0 4 4 row48_0 row48_4) row48_8) row48_12) row48_16) row48_20)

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
def row49_20 : segmentCheck (checkAt 49) 20 2 = true := by decide +kernel

theorem lane49 : passRow 49 = true :=
  lane_segment (@segment_join (checkAt 49) 0 20 2 (@segment_join (checkAt 49) 0 16 4 (@segment_join (checkAt 49) 0 12 4 (@segment_join (checkAt 49) 0 8 4 (@segment_join (checkAt 49) 0 4 4 row49_0 row49_4) row49_8) row49_12) row49_16) row49_20)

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
def row50_20 : segmentCheck (checkAt 50) 20 1 = true := by decide +kernel

theorem lane50 : passRow 50 = true :=
  lane_segment (@segment_join (checkAt 50) 0 20 1 (@segment_join (checkAt 50) 0 16 4 (@segment_join (checkAt 50) 0 12 4 (@segment_join (checkAt 50) 0 8 4 (@segment_join (checkAt 50) 0 4 4 row50_0 row50_4) row50_8) row50_12) row50_16) row50_20)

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

theorem lane51 : passRow 51 = true :=
  lane_segment (@segment_join (checkAt 51) 0 16 4 (@segment_join (checkAt 51) 0 12 4 (@segment_join (checkAt 51) 0 8 4 (@segment_join (checkAt 51) 0 4 4 row51_0 row51_4) row51_8) row51_12) row51_16)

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
def row52_16 : segmentCheck (checkAt 52) 16 3 = true := by decide +kernel

theorem lane52 : passRow 52 = true :=
  lane_segment (@segment_join (checkAt 52) 0 16 3 (@segment_join (checkAt 52) 0 12 4 (@segment_join (checkAt 52) 0 8 4 (@segment_join (checkAt 52) 0 4 4 row52_0 row52_4) row52_8) row52_12) row52_16)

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
def row53_16 : segmentCheck (checkAt 53) 16 2 = true := by decide +kernel

theorem lane53 : passRow 53 = true :=
  lane_segment (@segment_join (checkAt 53) 0 16 2 (@segment_join (checkAt 53) 0 12 4 (@segment_join (checkAt 53) 0 8 4 (@segment_join (checkAt 53) 0 4 4 row53_0 row53_4) row53_8) row53_12) row53_16)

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
def row54_16 : segmentCheck (checkAt 54) 16 1 = true := by decide +kernel

theorem lane54 : passRow 54 = true :=
  lane_segment (@segment_join (checkAt 54) 0 16 1 (@segment_join (checkAt 54) 0 12 4 (@segment_join (checkAt 54) 0 8 4 (@segment_join (checkAt 54) 0 4 4 row54_0 row54_4) row54_8) row54_12) row54_16)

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

theorem lane55 : passRow 55 = true :=
  lane_segment (@segment_join (checkAt 55) 0 12 4 (@segment_join (checkAt 55) 0 8 4 (@segment_join (checkAt 55) 0 4 4 row55_0 row55_4) row55_8) row55_12)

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
def row56_12 : segmentCheck (checkAt 56) 12 3 = true := by decide +kernel

theorem lane56 : passRow 56 = true :=
  lane_segment (@segment_join (checkAt 56) 0 12 3 (@segment_join (checkAt 56) 0 8 4 (@segment_join (checkAt 56) 0 4 4 row56_0 row56_4) row56_8) row56_12)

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
def row57_12 : segmentCheck (checkAt 57) 12 2 = true := by decide +kernel

theorem lane57 : passRow 57 = true :=
  lane_segment (@segment_join (checkAt 57) 0 12 2 (@segment_join (checkAt 57) 0 8 4 (@segment_join (checkAt 57) 0 4 4 row57_0 row57_4) row57_8) row57_12)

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
def row58_12 : segmentCheck (checkAt 58) 12 1 = true := by decide +kernel

theorem lane58 : passRow 58 = true :=
  lane_segment (@segment_join (checkAt 58) 0 12 1 (@segment_join (checkAt 58) 0 8 4 (@segment_join (checkAt 58) 0 4 4 row58_0 row58_4) row58_8) row58_12)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row59_0 : segmentCheck (checkAt 59) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row59_4 : segmentCheck (checkAt 59) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row59_8 : segmentCheck (checkAt 59) 8 4 = true := by decide +kernel

theorem lane59 : passRow 59 = true :=
  lane_segment (@segment_join (checkAt 59) 0 8 4 (@segment_join (checkAt 59) 0 4 4 row59_0 row59_4) row59_8)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row60_0 : segmentCheck (checkAt 60) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row60_4 : segmentCheck (checkAt 60) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row60_8 : segmentCheck (checkAt 60) 8 3 = true := by decide +kernel

theorem lane60 : passRow 60 = true :=
  lane_segment (@segment_join (checkAt 60) 0 8 3 (@segment_join (checkAt 60) 0 4 4 row60_0 row60_4) row60_8)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row61_0 : segmentCheck (checkAt 61) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row61_4 : segmentCheck (checkAt 61) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row61_8 : segmentCheck (checkAt 61) 8 2 = true := by decide +kernel

theorem lane61 : passRow 61 = true :=
  lane_segment (@segment_join (checkAt 61) 0 8 2 (@segment_join (checkAt 61) 0 4 4 row61_0 row61_4) row61_8)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row62_0 : segmentCheck (checkAt 62) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row62_4 : segmentCheck (checkAt 62) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row62_8 : segmentCheck (checkAt 62) 8 1 = true := by decide +kernel

theorem lane62 : passRow 62 = true :=
  lane_segment (@segment_join (checkAt 62) 0 8 1 (@segment_join (checkAt 62) 0 4 4 row62_0 row62_4) row62_8)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row63_0 : segmentCheck (checkAt 63) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row63_4 : segmentCheck (checkAt 63) 4 4 = true := by decide +kernel

theorem lane63 : passRow 63 = true :=
  lane_segment (@segment_join (checkAt 63) 0 4 4 row63_0 row63_4)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row64_0 : segmentCheck (checkAt 64) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row64_4 : segmentCheck (checkAt 64) 4 3 = true := by decide +kernel

theorem lane64 : passRow 64 = true :=
  lane_segment (@segment_join (checkAt 64) 0 4 3 row64_0 row64_4)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row65_0 : segmentCheck (checkAt 65) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row65_4 : segmentCheck (checkAt 65) 4 2 = true := by decide +kernel

theorem lane65 : passRow 65 = true :=
  lane_segment (@segment_join (checkAt 65) 0 4 2 row65_0 row65_4)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row66_0 : segmentCheck (checkAt 66) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row66_4 : segmentCheck (checkAt 66) 4 1 = true := by decide +kernel

theorem lane66 : passRow 66 = true :=
  lane_segment (@segment_join (checkAt 66) 0 4 1 row66_0 row66_4)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row67_0 : segmentCheck (checkAt 67) 0 4 = true := by decide +kernel

theorem lane67 : passRow 67 = true :=
  lane_segment row67_0

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row68_0 : segmentCheck (checkAt 68) 0 3 = true := by decide +kernel

theorem lane68 : passRow 68 = true :=
  lane_segment row68_0

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row69_0 : segmentCheck (checkAt 69) 0 2 = true := by decide +kernel

theorem lane69 : passRow 69 = true :=
  lane_segment row69_0

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row70_0 : segmentCheck (checkAt 70) 0 1 = true := by decide +kernel

theorem lane70 : passRow 70 = true :=
  lane_segment row70_0

set_option maxHeartbeats 3000000 in
theorem all_lanes : ∀ y : Fin 71, passRow y.val=true := by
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

set_option maxHeartbeats 1500000 in
theorem numerical35 :
  let k : ℕ := 35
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
  have mass : 0 ≤ Mass3 70 F extra35 := by
    simp only [extra35, Mass3_add]
    exact (add_nonneg (testNorm_scalar norm35by1 norm35by1_valid F h0 sq)
      (testNorm_scalar norm35by5 norm35by5_valid F h0 sq))
  exact norm_dual (by decide : 70 ≤ 78) (by decide : 35 ≤ 70) F extra35 mass hz h0 h12 h23 rows
    price tax coeff (by decide +kernel) (by
      have hw := all_lanes
      unfold passRow at hw
      rw [screen_extra] at hw
      exact hw)

end Cut35

end ScalarDual

theorem OMA.solution : OMA.R_fermionic_k_body_purity_slater_maximal_R1_H2_R3_H4_R1_H1_R1.H1 := by
  intro k hl hu
  rcases (show k=34 ∨ k=35 by omega) with rfl|rfl
  · exact ScalarDual.Cut34.numerical34
  · exact ScalarDual.Cut35.numerical35
