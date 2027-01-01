import OMAStatements.S_mo_332593_c2
/-
# Proof sketch (disproof: the converse fails)

Work over `F = ZMod 3`. Let `g = psl₃(F₃)` with basis e12 e23 e13 e21 e32 e31 h (images of the
matrix units and of h = E11 - E22 in sl₃/F·I; in characteristic 3, I ∈ sl₃ is central). Let `L`
be the 10-dimensional Lie algebra with basis e12 … h, c1, c2, c3, the same brackets as `g` plus
the central terms [e12,e13] = c1, [e21,e31] = -c1, [e23,e21] = c2, [e32,e31] = c3 (the c's are
central). Both algebras are built from sparse structure constants `[e_i, e_j] = S i j • e_(T i j)`
on `Fin n → F`; the Jacobi identity is checked on basis triples by `decide +kernel`.

* `π : L → g` forgets c1, c2, c3: a surjective Lie algebra morphism whose kernel span{c1,c2,c3}
  is central (`piL`, `piL_surj`, `piL_ker`).
* `L` is perfect: every basis vector is a nonzero multiple of a bracket of basis vectors
  (`LL_perfect`).
* `g` is simple: for a root vector e_r with opposite root vector e_(-r), ad(e_r)² x = x_(-r) e_r
  for every x; so a nonzero ideal contains a root vector or h, then h (as [e_(-r), e_r] = ±h),
  then every root vector (as [e_r, h] = ±e_r). It is not abelian since [e12, e21] = h
  (`GG_simple`).
* `g` has an outer derivation: δ = ad E11 from pgl₃, which scales e12, e13 by 1, e21, e31 by -1
  and kills e23, e32, h. It is a derivation because the weights add along every nonzero
  structure constant; it is not inner because for any y the e12-coefficient of [y, e12] and the
  e23-coefficient of [y, e23] are both 2·y_h, while δ gives 1 and 0 (`deltaG_not_inner`).
* Every derivation D of `L` is inner: with d(b, a) the a-coordinate of D(e_b), the Leibniz rule
  on basis pairs gives linear equations `Rres`. Put x = Σ_r w_r d(h, r) e_r + 2 d(e12, e12) h
  (w = 1,1,2,2,2,1 on the root vectors). Each of the 100 identities d(b, a) = [x, e_b]_a is an
  explicit combination of at most seven Leibniz equations (the table `certL`, found by computer);
  the combination identity itself is checked by `decide +kernel` (`certL_ok`, `cert_solve`).
  So D = ad x (`LL_inner`).

Hence `L → g` is a perfect central extension of a simple Lie algebra in which every derivation of
`L` is inner while `g` has an outer derivation: the converse asked in the post is false.

Credits: the strategy (quotient of the universal central extension of a simple Lie algebra with
big H₂ and small nonzero Out by a suitable subspace) is YCor's comment on the MathOverflow post;
the asker (Salvatore Siciliano) noted in the comments that g may be over any field and of any
dimension and that he expected a negative answer; the forward direction and the case of the
universal central extension are Benkart–Moody, Algebras Groups Geom. 3 (1986), Thm 2.2; related: Feldvoss–Siciliano,
arXiv:2501.15560, Thm 3.1 (a criterion for such quotients, with no example where g has outer
derivations).
The explicit example and the certificate are new here.

@mjkang-estrella with Claude Opus 5.5.
-/

namespace OMA_mo_332593_c2_aux

open Finset

abbrev F := ZMod 3

variable {n : ℕ}

/-- bracket from structure constants -/
def br (c : Fin n → Fin n → Fin n → F) (x y : Fin n → F) : Fin n → F :=
  fun k => ∑ i, ∑ j, x i * y j * c i j k

/-- basis vector -/
def ev (i : Fin n) : Fin n → F := fun k => if i = k then 1 else 0

variable (c : Fin n → Fin n → Fin n → F)

lemma br_add_left (x y z : Fin n → F) : br c (x + y) z = br c x z + br c y z := by
  funext k; simp only [br, Pi.add_apply, add_mul, sum_add_distrib]

lemma br_add_right (x y z : Fin n → F) : br c x (y + z) = br c x y + br c x z := by
  funext k; simp only [br, Pi.add_apply, mul_add, add_mul, sum_add_distrib]

lemma br_smul_right (t : F) (x y : Fin n → F) : br c x (t • y) = t • br c x y := by
  funext k; simp only [br, Pi.smul_apply, smul_eq_mul, mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

lemma br_self (hanti : ∀ i j k, c i j k = - c j i k) (x : Fin n → F) : br c x x = 0 := by
  funext k
  have h1 : br c x x k = - br c x x k := by
    simp only [br]
    conv_lhs => rw [sum_comm]
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [hanti]; ring
  have h2 : (2 : F) * br c x x k = 0 := by linear_combination h1
  have h3 : br c x x k = 2 * 2 * br c x x k := by
    have : (2 : F) * 2 = 1 := by decide
    rw [this, one_mul]
  simp only [Pi.zero_apply]
  rw [h3, mul_assoc, h2, mul_zero]

lemma s_lkij (f : Fin n → Fin n → Fin n → Fin n → F) :
    ∑ l, ∑ k, ∑ i, ∑ j, f i j k l = ∑ i, ∑ j, ∑ k, ∑ l, f i j k l := by
  calc ∑ l, ∑ k, ∑ i, ∑ j, f i j k l = ∑ l, ∑ i, ∑ j, ∑ k, f i j k l := by
        refine sum_congr rfl fun l _ => ?_
        rw [sum_comm]; refine sum_congr rfl fun i _ => ?_; rw [sum_comm]
    _ = ∑ i, ∑ j, ∑ k, ∑ l, f i j k l := by
        rw [sum_comm]; refine sum_congr rfl fun i _ => ?_
        rw [sum_comm]; refine sum_congr rfl fun j _ => ?_
        rw [sum_comm]

lemma s_jlik (f : Fin n → Fin n → Fin n → Fin n → F) :
    ∑ j, ∑ l, ∑ i, ∑ k, f i j k l = ∑ i, ∑ j, ∑ k, ∑ l, f i j k l := by
  calc ∑ j, ∑ l, ∑ i, ∑ k, f i j k l = ∑ j, ∑ i, ∑ k, ∑ l, f i j k l := by
        refine sum_congr rfl fun j _ => ?_
        rw [sum_comm]; refine sum_congr rfl fun i _ => ?_; rw [sum_comm]
    _ = ∑ i, ∑ j, ∑ k, ∑ l, f i j k l := by rw [sum_comm]

lemma br_br_right (x y z : Fin n → F) (m : Fin n) :
    br c x (br c y z) m = ∑ i, ∑ j, ∑ k, ∑ l, x i * y j * z k * (c j k l * c i l m) := by
  simp only [br, mul_sum, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  refine sum_congr rfl fun l _ => ?_
  ring

lemma br_br_left (x y z : Fin n → F) (m : Fin n) :
    br c (br c x y) z m = ∑ i, ∑ j, ∑ k, ∑ l, x i * y j * z k * (c i j l * c l k m) := by
  simp only [br, sum_mul]
  refine (s_lkij (fun i j k l => x i * y j * c i j l * z k * c l k m)).trans ?_
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ =>
    sum_congr rfl fun l _ => ?_
  ring

lemma br_br_mid (x y z : Fin n → F) (m : Fin n) :
    br c y (br c x z) m = ∑ i, ∑ j, ∑ k, ∑ l, x i * y j * z k * (c i k l * c j l m) := by
  simp only [br, mul_sum, sum_mul]
  refine (s_jlik (fun i j k l => y j * (x i * z k * c i k l) * c j l m)).trans ?_
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ =>
    sum_congr rfl fun l _ => ?_
  ring

lemma br_leibniz
    (hjac : ∀ i j k m, ∑ l, c j k l * c i l m = ∑ l, c i j l * c l k m + ∑ l, c i k l * c j l m)
    (x y z : Fin n → F) : br c x (br c y z) = br c (br c x y) z + br c y (br c x z) := by
  funext m
  rw [Pi.add_apply, br_br_right, br_br_left, br_br_mid, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [← mul_sum, ← mul_sum, ← mul_sum, hjac, mul_add]

/-- sparse structure constants: `[e_i, e_j] = S i j • e_(T i j)` -/
def cc (T : Fin n → Fin n → Fin n) (S : Fin n → Fin n → F) (i j k : Fin n) : F :=
  if T i j = k then S i j else 0

lemma sum_cc_mul (T : Fin n → Fin n → Fin n) (S : Fin n → Fin n → F) (j k : Fin n)
    (g : Fin n → F) : ∑ l, cc T S j k l * g l = S j k * g (T j k) := by
  simp only [cc, ite_mul, zero_mul, sum_ite_eq, mem_univ, if_true]

lemma jac_of_sparse (T : Fin n → Fin n → Fin n) (S : Fin n → Fin n → F)
    (h : ∀ i j k m, S j k * cc T S i (T j k) m =
      S i j * cc T S (T i j) k m + S i k * cc T S j (T i k) m) :
    ∀ i j k m, ∑ l, cc T S j k l * cc T S i l m =
      ∑ l, cc T S i j l * cc T S l k m + ∑ l, cc T S i k l * cc T S j l m := by
  intro i j k m
  rw [sum_cc_mul, sum_cc_mul, sum_cc_mul (g := fun l => cc T S j l m)]
  exact h i j k m

/-- the 10-dimensional algebra `L`: basis e12 e23 e13 e21 e32 e31 h c1 c2 c3 -/
def TL : Fin 10 → Fin 10 → Fin 10 :=
  ![![0, 2, 7, 6, 0, 4, 0, 0, 0, 0],
    ![2, 0, 0, 8, 6, 3, 1, 0, 0, 0],
    ![7, 0, 0, 1, 0, 6, 2, 0, 0, 0],
    ![6, 8, 1, 0, 5, 7, 3, 0, 0, 0],
    ![0, 6, 0, 5, 0, 9, 4, 0, 0, 0],
    ![4, 3, 6, 7, 9, 0, 5, 0, 0, 0],
    ![0, 1, 2, 3, 4, 5, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

def SL : Fin 10 → Fin 10 → F :=
  ![![0, 1, 1, 1, 0, 2, 1, 0, 0, 0],
    ![2, 0, 0, 1, 1, 1, 1, 0, 0, 0],
    ![2, 0, 0, 2, 1, 2, 2, 0, 0, 0],
    ![2, 2, 1, 0, 2, 2, 2, 0, 0, 0],
    ![0, 2, 2, 1, 0, 1, 2, 0, 0, 0],
    ![1, 2, 1, 1, 2, 0, 1, 0, 0, 0],
    ![2, 2, 1, 1, 1, 2, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

/-- `psl_3(F_3)`: basis e12 e23 e13 e21 e32 e31 h -/
def TG : Fin 7 → Fin 7 → Fin 7 :=
  ![![0, 2, 0, 6, 0, 4, 0],
    ![2, 0, 0, 0, 6, 3, 1],
    ![0, 0, 0, 1, 0, 6, 2],
    ![6, 0, 1, 0, 5, 0, 3],
    ![0, 6, 0, 5, 0, 0, 4],
    ![4, 3, 6, 0, 0, 0, 5],
    ![0, 1, 2, 3, 4, 5, 0]]

def SG : Fin 7 → Fin 7 → F :=
  ![![0, 1, 0, 1, 0, 2, 1],
    ![2, 0, 0, 0, 1, 1, 1],
    ![0, 0, 0, 2, 1, 2, 2],
    ![2, 0, 1, 0, 2, 0, 2],
    ![0, 2, 2, 1, 0, 0, 2],
    ![1, 2, 1, 0, 0, 0, 1],
    ![2, 2, 1, 1, 1, 2, 0]]

abbrev cL := cc TL SL
abbrev cG := cc TG SG

lemma antiL : ∀ i j k, cL i j k = - cL j i k := by decide +kernel
lemma antiG : ∀ i j k, cG i j k = - cG j i k := by decide +kernel

lemma jacL : ∀ i j k m, ∑ l, cL j k l * cL i l m = ∑ l, cL i j l * cL l k m + ∑ l, cL i k l * cL j l m :=
  jac_of_sparse TL SL (by decide +kernel)

lemma jacG : ∀ i j k m, ∑ l, cG j k l * cG i l m = ∑ l, cG i j l * cG l k m + ∑ l, cG i k l * cG j l m :=
  jac_of_sparse TG SG (by decide +kernel)

def LL : Type := Fin 10 → F
def GG : Type := Fin 7 → F

instance : AddCommGroup LL := inferInstanceAs (AddCommGroup (Fin 10 → F))
instance : Module F LL := inferInstanceAs (Module F (Fin 10 → F))
instance : AddCommGroup GG := inferInstanceAs (AddCommGroup (Fin 7 → F))
instance : Module F GG := inferInstanceAs (Module F (Fin 7 → F))

instance : LieRing LL :=
  { (inferInstance : AddCommGroup LL) with
    bracket := br cL
    add_lie := br_add_left cL
    lie_add := br_add_right cL
    lie_self := br_self cL antiL
    leibniz_lie := br_leibniz cL jacL }

instance : LieAlgebra F LL :=
  { (inferInstance : Module F LL) with lie_smul := br_smul_right cL }

instance : LieRing GG :=
  { (inferInstance : AddCommGroup GG) with
    bracket := br cG
    add_lie := br_add_left cG
    lie_add := br_add_right cG
    lie_self := br_self cG antiG
    leibniz_lie := br_leibniz cG jacG }

instance : LieAlgebra F GG :=
  { (inferInstance : Module F GG) with lie_smul := br_smul_right cG }

lemma lieL (x y : LL) : ⁅x, y⁆ = br cL x y := rfl
lemma lieG (x y : GG) : ⁅x, y⁆ = br cG x y := rfl

section Der
variable {n : ℕ} (c : Fin n → Fin n → Fin n → F)

def Rres (d : Fin n → Fin n → F) (i j a : Fin n) : F :=
  ∑ t, c i j t * d t a - ∑ q, d j q * c i q a + ∑ q, d i q * c j q a

def rho (i j a b' a' : Fin n) : F :=
  (if a' = a then c i j b' else 0) - (if b' = j then c i a' a else 0) +
    (if b' = i then c j a' a else 0)

lemma Rres_eq (d : Fin n → Fin n → F) (i j a : Fin n) :
    Rres c d i j a = ∑ b', ∑ a', rho c i j a b' a' * d b' a' := by
  simp only [rho, add_mul, sub_mul, sum_add_distrib, sum_sub_distrib, ite_mul, zero_mul,
    sum_ite_irrel, sum_const_zero, sum_ite_eq', mem_univ, if_true, Rres]
  simp only [mul_comm]

def xOf (ξ : Fin n → Fin n → Fin n → F) (d : Fin n → Fin n → F) : Fin n → F :=
  fun p => ∑ b', ∑ a', ξ p b' a' * d b' a'

def tau (ξ : Fin n → Fin n → Fin n → F) (b a b' a' : Fin n) : F :=
  (if b' = b ∧ a' = a then 1 else 0) - ∑ p, ξ p b' a' * c p b a

lemma tau_eq (ξ : Fin n → Fin n → Fin n → F) (d : Fin n → Fin n → F) (b a : Fin n) :
    d b a - ∑ p, xOf ξ d p * c p b a = ∑ b', ∑ a', tau c ξ b a b' a' * d b' a' := by
  have h1 : ∑ b', ∑ a', (if b' = b ∧ a' = a then (1:F) else 0) * d b' a' = d b a := by
    simp only [ite_and, ite_mul, one_mul, zero_mul, sum_ite_irrel, sum_const_zero, sum_ite_eq',
      mem_univ, if_true]
  have h2 : ∑ b', ∑ a', (∑ p, ξ p b' a' * c p b a) * d b' a' = ∑ p, xOf ξ d p * c p b a := by
    simp only [xOf, sum_mul]
    calc _ = ∑ b', ∑ p, ∑ a', ξ p b' a' * c p b a * d b' a' :=
          sum_congr rfl fun _ _ => sum_comm
      _ = _ := by
          rw [sum_comm]
          exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  simp only [tau, sub_mul, sum_sub_distrib, h1, h2]

lemma list_sum_mul_sum {α : Type*} (l : List α) (f : α → Fin n → Fin n → F) (d : Fin n → Fin n → F) :
    ∑ b', ∑ a', (l.map fun q => f q b' a').sum * d b' a' =
      (l.map fun q => ∑ b', ∑ a', f q b' a' * d b' a').sum := by
  induction l with
  | nil => simp
  | cons q l ih =>
    simp only [List.map_cons, List.sum_cons, add_mul, sum_add_distrib, ih]

lemma cert_solve (ξ : Fin n → Fin n → Fin n → F) (cert : Fin n → Fin n → List (F × Fin n × Fin n × Fin n))
    (hcert : ∀ b a b' a', tau c ξ b a b' a' =
      List.sum
      ((cert b a).map fun q => q.1 * rho c q.2.1 q.2.2.1 q.2.2.2 b' a'))
    (d : Fin n → Fin n → F) (hR : ∀ i j a, Rres c d i j a = 0) (b a : Fin n) :
    d b a = ∑ p, xOf ξ d p * c p b a := by
  rw [← sub_eq_zero, tau_eq]
  simp only [hcert]
  rw [list_sum_mul_sum (cert b a) (fun q b' a' => q.1 * rho c q.2.1 q.2.2.1 q.2.2.2 b' a') d]
  have : ∀ q : F × Fin n × Fin n × Fin n,
      ∑ b', ∑ a', q.1 * rho c q.2.1 q.2.2.1 q.2.2.2 b' a' * d b' a' = 0 := by
    intro q
    simp only [mul_assoc, ← mul_sum, ← Rres_eq, hR, mul_zero]
  simp only [this, List.map_const', List.sum_replicate, smul_zero]

end Der

def certL : Fin 10 → Fin 10 → List (F × Fin 10 × Fin 10 × Fin 10) :=
  ![![[], [(2, 0, 3, 8), (2, 2, 5, 8)], [(1, 0, 3, 1)], [(1, 0, 4, 5)], [(2, 0, 3, 5)], [(1, 0, 4, 9)], [(2, 0, 3, 3)], [(1, 0, 6, 7)], [(1, 0, 6, 8)], [(1, 0, 6, 9)]],
    ![[(2, 1, 2, 7)], [(1, 0, 2, 7), (1, 1, 5, 3), (1, 2, 3, 1), (1, 3, 5, 7)], [(2, 1, 4, 0)], [(1, 1, 4, 5)], [(1, 1, 2, 0)], [(1, 1, 4, 9), (2, 0, 3, 9)], [(2, 1, 4, 4)], [(1, 1, 6, 7)], [(1, 1, 6, 8)], [(1, 1, 6, 9)]],
    ![[(1, 2, 5, 4)], [(2, 2, 5, 3)], [(1, 0, 1, 2), (1, 0, 2, 7), (1, 1, 5, 3), (1, 2, 3, 1), (1, 3, 5, 7)], [(2, 1, 2, 8)], [(2, 0, 3, 9), (2, 2, 5, 9)], [(1, 0, 1, 5)], [(1, 2, 5, 5)], [(2, 2, 6, 7)], [(2, 2, 6, 8)], [(1, 0, 1, 9)]],
    ![[(1, 1, 5, 0)], [(2, 0, 3, 2)], [(1, 1, 4, 7), (2, 0, 3, 7), (2, 0, 4, 9)], [(1, 0, 5, 4), (1, 3, 4, 5)], [(1, 1, 2, 7), (1, 1, 5, 4)], [(1, 0, 3, 4)], [(2, 0, 3, 0)], [(2, 3, 6, 7)], [(2, 3, 6, 8)], [(2, 3, 6, 9)]],
    ![[(1, 1, 4, 2)], [(2, 0, 4, 2)], [(2, 0, 4, 7)], [(2, 1, 4, 8), (2, 2, 5, 8)], [(2, 0, 5, 4), (2, 0, 1, 2), (2, 0, 2, 7), (1, 1, 5, 3), (2, 3, 5, 7)], [(2, 1, 4, 3)], [(2, 1, 4, 1)], [(2, 4, 6, 7)], [(2, 0, 5, 8)], [(2, 4, 6, 9)]],
    ![[(1, 1, 2, 8), (1, 1, 4, 7), (1, 2, 5, 7)], [(1, 0, 2, 8), (1, 3, 5, 8)], [(2, 3, 4, 2)], [(1, 2, 5, 1)], [(2, 2, 5, 0)], [(2, 0, 1, 2), (2, 0, 2, 7), (1, 1, 5, 3), (2, 3, 5, 7)], [(1, 2, 5, 2)], [(1, 5, 6, 7)], [(1, 5, 6, 8)], [(1, 5, 6, 9)]],
    ![[], [], [], [], [], [], [(2, 0, 6, 0)], [(1, 1, 4, 7)], [(2, 2, 5, 8)], [(1, 0, 3, 9)]],
    ![[(1, 1, 7, 2)], [(2, 0, 7, 2)], [(2, 0, 7, 7)], [(1, 0, 2, 3)], [(2, 1, 7, 6)], [(1, 0, 2, 5)], [(2, 0, 7, 0)], [(1, 0, 1, 2), (1, 0, 2, 7), (1, 0, 2, 7), (1, 1, 5, 3), (1, 2, 3, 1), (1, 3, 5, 7)], [(1, 0, 2, 8)], [(1, 0, 2, 9)]],
    ![[(1, 1, 3, 0)], [(2, 0, 8, 2)], [(2, 0, 8, 7)], [(2, 0, 8, 6)], [(1, 1, 3, 4)], [(1, 0, 8, 4)], [(2, 0, 8, 0)], [(1, 1, 3, 7), (1, 1, 4, 9), (2, 0, 3, 9)], [(1, 1, 3, 8), (1, 0, 5, 4), (1, 3, 4, 5), (1, 0, 2, 7), (1, 1, 5, 3), (1, 2, 3, 1), (1, 3, 5, 7)], [(1, 1, 3, 9)]],
    ![[(1, 1, 9, 2)], [(2, 0, 9, 2)], [(2, 0, 9, 7)], [(2, 0, 9, 6)], [(2, 1, 9, 6)], [(1, 0, 9, 4)], [(2, 0, 9, 0)], [(1, 1, 4, 8), (1, 2, 5, 8), (1, 4, 5, 7)], [(1, 4, 5, 8)], [(1, 4, 5, 9), (2, 0, 5, 4), (1, 0, 1, 2), (1, 0, 2, 7), (2, 1, 5, 3), (1, 3, 5, 7)]]]

def wv : Fin 10 → F := ![1, 1, 2, 2, 2, 1, 0, 0, 0, 0]

def xiL (p b' a' : Fin 10) : F :=
  (if p.val < 6 ∧ b' = 6 ∧ a' = p then wv p else 0) + (if p = 6 ∧ b' = 0 ∧ a' = 0 then 2 else 0)

lemma certL_ok : ∀ b a b' a', tau cL xiL b a b' a' =
    List.sum ((certL b a).map fun q => q.1 * rho cL q.2.1 q.2.2.1 q.2.2.2 b' a') := by
  decide +kernel


lemma br_ev_left {n : ℕ} (c : Fin n → Fin n → Fin n → F) (i : Fin n) (y : Fin n → F) (k : Fin n) :
    br c (ev i) y k = ∑ q, y q * c i q k := by
  simp only [br, ev, ite_mul, one_mul, zero_mul, sum_ite_irrel, sum_const_zero, sum_ite_eq,
    mem_univ, if_true]

lemma br_ev_right {n : ℕ} (c : Fin n → Fin n → Fin n → F) (x : Fin n → F) (j k : Fin n) :
    br c x (ev j) k = ∑ p, x p * c p j k := by
  simp only [br, ev, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, sum_ite_eq, mem_univ, if_true]

lemma br_ev_ev {n : ℕ} (c : Fin n → Fin n → Fin n → F) (i j k : Fin n) :
    br c (ev i) (ev j) k = c i j k := by
  rw [br_ev_left]; simp only [ev, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, if_true]

/-- view a coordinate vector as an element of `LL` -/
def LL.mk (v : Fin 10 → F) : LL := v
/-- coordinates of an element of `LL` -/
def LL.get (x : LL) : Fin 10 → F := x

@[simp] lemma LL.get_mk (v : Fin 10 → F) : LL.get (LL.mk v) = v := rfl
lemma LL.get_sub (x y : LL) : LL.get (x - y) = LL.get x - LL.get y := rfl
lemma LL.get_smul (t : F) (x : LL) : LL.get (t • x) = t • LL.get x := rfl
lemma LL.get_sum {ι : Type*} (s : Finset ι) (f : ι → LL) :
    LL.get (∑ i ∈ s, f i) = ∑ i ∈ s, LL.get (f i) := rfl
lemma LL.get_lie (x y : LL) : LL.get ⁅x, y⁆ = br cL (LL.get x) (LL.get y) := rfl
lemma LL.ext' {x y : LL} (h : ∀ a, LL.get x a = LL.get y a) : x = y := funext h

lemma ad_LL (x y : LL) : LieDerivation.ad F LL x y = ⁅x, y⁆ := by
  simp

section LLder
variable (D : LieDerivation F LL LL)

lemma D_apply (y : LL) (a : Fin 10) :
    LL.get (D y) a = ∑ b, LL.get y b * LL.get (D (LL.mk (ev b))) a := by
  have hy : y = ∑ b, LL.get y b • LL.mk (ev b) := pi_eq_sum_univ (LL.get y)
  conv_lhs => rw [hy]
  rw [map_sum, LL.get_sum, Finset.sum_apply]
  simp only [map_smul, LL.get_smul, Pi.smul_apply, smul_eq_mul]

def dOf : Fin 10 → Fin 10 → F := fun b a => LL.get (D (LL.mk (ev b))) a

lemma Rres_zero (i j a : Fin 10) : Rres cL (dOf D) i j a = 0 := by
  have h := congrFun (congrArg LL.get (D.apply_lie_eq_sub (LL.mk (ev i)) (LL.mk (ev j)))) a
  rw [D_apply] at h
  simp only [LL.get_sub, Pi.sub_apply, LL.get_lie, LL.get_mk, br_ev_ev] at h
  simp only [br_ev_left] at h
  unfold Rres dOf
  linear_combination h

lemma LL_inner : ∃ x : LL, LieDerivation.ad F LL x = D := by
  refine ⟨LL.mk (xOf xiL (dOf D)), ?_⟩
  ext y
  rw [ad_LL]
  refine LL.ext' fun a => ?_
  rw [D_apply, LL.get_lie, LL.get_mk]
  have hd := cert_solve cL xiL certL certL_ok (dOf D) (Rres_zero D)
  simp only [br]
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  rw [show LL.get (D (LL.mk (ev q))) a = dOf D q a from rfl, hd q a, mul_sum]
  exact sum_congr rfl fun p _ => by ring

end LLder

/-! ### `GG = psl₃(F₃)` -/

/-- view a coordinate vector as an element of `GG` -/
def GG.mk (v : Fin 7 → F) : GG := v
/-- coordinates of an element of `GG` -/
def GG.get (x : GG) : Fin 7 → F := x

@[simp] lemma GG.get_mk (v : Fin 7 → F) : GG.get (GG.mk v) = v := rfl
lemma GG.get_smul (t : F) (x : GG) : GG.get (t • x) = t • GG.get x := rfl
lemma GG.get_zero : GG.get 0 = 0 := rfl
lemma GG.get_lie (x y : GG) : GG.get ⁅x, y⁆ = br cG (GG.get x) (GG.get y) := rfl
lemma GG.ext' {x y : GG} (h : ∀ a, GG.get x a = GG.get y a) : x = y := funext h

lemma ad_GG (x y : GG) : LieDerivation.ad F GG x y = ⁅x, y⁆ := by
  simp

/-- the outer derivation: weights of `ad E₁₁` from `pgl₃` -/
def wd : Fin 7 → F := ![1, 0, 1, 2, 0, 2, 0]

lemma wd_ok : ∀ i j k, cG i j k * (wd k - wd i - wd j) = 0 := by decide +kernel

lemma br_diag_der {n : ℕ} (c : Fin n → Fin n → Fin n → F) (hanti : ∀ i j k, c i j k = - c j i k)
    (w : Fin n → F) (hw : ∀ i j k, c i j k * (w k - w i - w j) = 0) (x y : Fin n → F) (k : Fin n) :
    w k * br c x y k = br c x (fun j => w j * y j) k - br c y (fun j => w j * x j) k := by
  simp only [br]
  rw [sum_comm (f := fun i j => y i * (w j * x j) * c i j k), mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [hanti j i k]
  linear_combination (x i * y j) * hw i j k

/-- the derivation `δ` of `GG` -/
def deltaG : LieDerivation F GG GG where
  toFun x := GG.mk fun k => wd k * GG.get x k
  map_add' x y := by
    apply GG.ext'; intro k
    show wd k * (GG.get x k + GG.get y k) = wd k * GG.get x k + wd k * GG.get y k
    ring
  map_smul' t x := by
    apply GG.ext'; intro k
    show wd k * (t * GG.get x k) = t * (wd k * GG.get x k)
    ring
  leibniz' a b := by
    apply GG.ext'; intro k
    exact br_diag_der cG antiG wd wd_ok (GG.get a) (GG.get b) k

lemma deltaG_apply (x : GG) (k : Fin 7) : GG.get (deltaG x) k = wd k * GG.get x k := rfl

lemma cG_col0 : ∀ p, cG p 0 0 = if p = 6 then 2 else 0 := by decide +kernel
lemma cG_col1 : ∀ p, cG p 1 1 = if p = 6 then 2 else 0 := by decide +kernel

lemma deltaG_not_inner : ¬ ∃ x : GG, LieDerivation.ad F GG x = deltaG := by
  rintro ⟨x, hx⟩
  have h1 := congrArg (fun D : LieDerivation F GG GG => GG.get (D (GG.mk (ev 0))) 0) hx
  have h2 := congrArg (fun D : LieDerivation F GG GG => GG.get (D (GG.mk (ev 1))) 1) hx
  simp only [ad_GG, GG.get_lie, GG.get_mk, br_ev_right, deltaG_apply, cG_col0, cG_col1,
    mul_ite, mul_zero, sum_ite_eq', mem_univ, if_true] at h1 h2
  have e0 : wd 0 * ev (0 : Fin 7) 0 = (1 : F) := by decide
  have e1 : wd 1 * ev (1 : Fin 7) 1 = (0 : F) := by decide
  rw [e0] at h1
  rw [e1] at h2
  exact absurd (h1.symm.trans h2) (by decide)

/-! ### `GG` is simple -/

lemma GG.lie_ev_ev (i j : Fin 7) :
    ⁅GG.mk (ev i), GG.mk (ev j)⁆ = SG i j • GG.mk (ev (TG i j)) := by
  apply GG.ext'; intro k
  rw [GG.get_lie, GG.get_mk, GG.get_mk, br_ev_ev, GG.get_smul, GG.get_mk]
  simp only [cc, ev, Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]

/-- opposite root -/
def opp : Fin 7 → Fin 7 := ![3, 4, 5, 0, 1, 2, 6]

lemma T1 : ∀ k : Fin 7, k.val < 6 → ∀ q m : Fin 7,
    SG (opp k) q * cG (opp k) (TG (opp k) q) m = if q = k ∧ m = opp k then 1 else 0 := by
  decide +kernel
lemma T3 : ∀ k : Fin 7, k.val < 6 → TG k (opp k) = 6 ∧ SG k (opp k) ≠ 0 := by decide +kernel
lemma T4 : ∀ r : Fin 7, r.val < 6 → TG r 6 = r ∧ SG r 6 ≠ 0 := by decide +kernel

lemma GG.lie_lie_ev (k : Fin 7) (hk : k.val < 6) (x : GG) :
    ⁅GG.mk (ev (opp k)), ⁅GG.mk (ev (opp k)), x⁆⁆ = GG.get x k • GG.mk (ev (opp k)) := by
  apply GG.ext'; intro m
  rw [GG.get_lie, GG.get_lie, GG.get_mk, br_ev_left, GG.get_smul, GG.get_mk]
  simp only [br_ev_left, sum_mul]
  rw [sum_comm]
  simp only [mul_assoc, ← mul_sum, sum_cc_mul, T1 k hk, mul_ite, mul_one, mul_zero, ite_and,
    sum_ite_eq', mem_univ, if_true, Pi.smul_apply, smul_eq_mul, ev]
  by_cases hm : m = opp k
  · subst hm; simp
  · simp [hm, Ne.symm hm]

lemma smul_mem_cancel {I : LieIdeal F GG} {t : F} (ht : t ≠ 0) {v : GG} (h : t • v ∈ I) : v ∈ I := by
  have := I.smul_mem t⁻¹ h
  rwa [smul_smul, inv_mul_cancel₀ ht, one_smul] at this

lemma GG_eq_sum (y : GG) : y = ∑ b, GG.get y b • GG.mk (ev b) := pi_eq_sum_univ (GG.get y)

lemma GG_simple : LieAlgebra.IsSimple F GG where
  eq_bot_or_eq_top I := by
    by_cases h : ∀ x ∈ I, x = 0
    · left
      exact eq_bot_iff.mpr fun x hx => (LieSubmodule.mem_bot x).mpr (h x hx)
    right
    push Not at h
    obtain ⟨x, hxI, hx0⟩ := h
    -- the Cartan element `h = e 6` lies in `I`
    have hh : GG.mk (ev 6) ∈ I := by
      by_cases hr : ∃ k : Fin 7, k.val < 6 ∧ GG.get x k ≠ 0
      · obtain ⟨k, hk, hxk⟩ := hr
        have h1 : GG.mk (ev (opp k)) ∈ I := by
          have := I.lie_mem (x := GG.mk (ev (opp k))) (I.lie_mem (x := GG.mk (ev (opp k))) hxI)
          rw [GG.lie_lie_ev k hk] at this
          exact smul_mem_cancel hxk this
        have h2 := I.lie_mem (x := GG.mk (ev k)) h1
        rw [GG.lie_ev_ev, (T3 k hk).1] at h2
        exact smul_mem_cancel (T3 k hk).2 h2
      · push Not at hr
        have hx6 : GG.get x 6 ≠ 0 := by
          intro h6
          apply hx0
          apply GG.ext'; intro k
          by_cases hk : k.val < 6
          · exact hr k hk
          · have : k = 6 := by omega
            subst this; exact h6
        have hxe : x = GG.get x 6 • GG.mk (ev 6) := by
          apply GG.ext'; intro k
          rw [GG.get_smul, GG.get_mk]
          by_cases hk : k.val < 6
          · rw [hr k hk]; simp only [Pi.smul_apply, smul_eq_mul, ev]
            have : (6 : Fin 7) ≠ k := by intro h; subst h; simp at hk
            simp [this]
          · have : k = 6 := by omega
            subst this; simp [ev]
        rw [hxe] at hxI
        exact smul_mem_cancel hx6 hxI
    have hall : ∀ b : Fin 7, GG.mk (ev b) ∈ I := by
      intro b
      by_cases hb : b.val < 6
      · have h2 := I.lie_mem (x := GG.mk (ev b)) hh
        rw [GG.lie_ev_ev, (T4 b hb).1] at h2
        exact smul_mem_cancel (T4 b hb).2 h2
      · have : b = 6 := by omega
        subst this; exact hh
    refine eq_top_iff.mpr fun y _ => ?_
    rw [GG_eq_sum y]
    exact sum_mem fun b _ => I.smul_mem _ (hall b)
  non_abelian := by
    intro hab
    have h := congrArg (fun z => GG.get z 6) (trivial_lie_zero GG GG (GG.mk (ev 0)) (GG.mk (ev 3)))
    simp only [GG.get_lie, GG.get_mk, br_ev_ev, GG.get_zero, Pi.zero_apply] at h
    revert h; decide


/-! ### the projection `π : LL → GG` -/

lemma br_restrict {a b : ℕ} (c : Fin (a + b) → Fin (a + b) → Fin (a + b) → F)
    (c' : Fin a → Fin a → Fin a → F)
    (h1 : ∀ i j k, c (Fin.castAdd b i) (Fin.castAdd b j) (Fin.castAdd b k) = c' i j k)
    (h2 : ∀ i j k, c (Fin.natAdd a i) j (Fin.castAdd b k) = 0)
    (h3 : ∀ i j k, c i (Fin.natAdd a j) (Fin.castAdd b k) = 0)
    (x y : Fin (a + b) → F) (k : Fin a) :
    br c x y (Fin.castAdd b k) =
      br c' (fun i => x (Fin.castAdd b i)) (fun i => y (Fin.castAdd b i)) k := by
  simp only [br, Fin.sum_univ_add, h1, h2, h3, mul_zero, sum_const_zero, add_zero]

lemma R1 : ∀ i j k : Fin 7, cL (Fin.castAdd 3 i) (Fin.castAdd 3 j) (Fin.castAdd 3 k) = cG i j k := by
  decide +kernel
lemma R2 : ∀ (i : Fin 3) (j : Fin 10) (k : Fin 7), cL (Fin.natAdd 7 i) j (Fin.castAdd 3 k) = 0 := by
  decide +kernel
lemma R3 : ∀ (i : Fin 10) (j : Fin 3) (k : Fin 7), cL i (Fin.natAdd 7 j) (Fin.castAdd 3 k) = 0 := by
  decide +kernel
lemma R4 : ∀ (i : Fin 10) (j : Fin 3) (k : Fin 10), cL i (Fin.natAdd 7 j) k = 0 := by
  decide +kernel

/-- the projection onto the first seven coordinates -/
def piL : LL →ₗ⁅F⁆ GG where
  toFun x := GG.mk fun k => LL.get x (Fin.castAdd 3 k)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' {x y} := by
    apply GG.ext'; intro k
    rw [GG.get_lie, GG.get_mk, GG.get_mk, GG.get_mk, LL.get_lie]
    exact br_restrict (a := 7) (b := 3) cL cG R1 R2 R3 (LL.get x) (LL.get y) k

lemma piL_apply (x : LL) (k : Fin 7) : GG.get (piL x) k = LL.get x (Fin.castAdd 3 k) := rfl

lemma piL_surj : Function.Surjective piL := by
  intro y
  refine ⟨LL.mk (Fin.append (GG.get y) (0 : Fin 3 → F)), ?_⟩
  apply GG.ext'; intro k
  rw [piL_apply, LL.get_mk]
  exact Fin.append_left _ _ k

lemma piL_ker : piL.ker ≤ LieAlgebra.center F LL := by
  intro x hx
  rw [LieHom.mem_ker] at hx
  have hx' : ∀ k : Fin 7, LL.get x (Fin.castAdd 3 k) = 0 := fun k => by
    rw [← piL_apply, hx]; rfl
  rw [LieModule.mem_maxTrivSubmodule]
  intro y
  apply LL.ext'; intro m
  rw [LL.get_lie]
  show br cL (LL.get y) (LL.get x) m = 0
  simp only [br]
  refine sum_eq_zero fun i _ => ?_
  rw [show (Finset.univ : Finset (Fin 10)) = (Finset.univ : Finset (Fin (7 + 3))) from rfl,
    Fin.sum_univ_add]
  simp only [hx', R4, mul_zero, zero_mul, sum_const_zero, add_zero]

/-! ### `LL` is perfect -/

lemma LL.lie_ev_ev (i j : Fin 10) :
    ⁅LL.mk (ev i), LL.mk (ev j)⁆ = SL i j • LL.mk (ev (TL i j)) := by
  apply LL.ext'; intro k
  rw [LL.get_lie, LL.get_mk, LL.get_mk, br_ev_ev, LL.get_smul, LL.get_mk]
  simp only [cc, ev, Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]

def P1 : Fin 10 → Fin 10 := ![0, 1, 0, 1, 0, 5, 0, 0, 1, 4]
def P2 : Fin 10 → Fin 10 := ![6, 6, 1, 5, 5, 6, 3, 2, 3, 5]

lemma T5 : ∀ b : Fin 10, TL (P1 b) (P2 b) = b ∧ SL (P1 b) (P2 b) ≠ 0 := by decide +kernel

lemma LL_eq_sum (y : LL) : y = ∑ b, LL.get y b • LL.mk (ev b) := pi_eq_sum_univ (LL.get y)

lemma LL_perfect : ⁅(⊤ : LieIdeal F LL), (⊤ : LieIdeal F LL)⁆ = ⊤ := by
  refine eq_top_iff.mpr fun y _ => ?_
  rw [LL_eq_sum y]
  refine sum_mem fun b _ => SMulMemClass.smul_mem _ ?_
  have h := LieSubmodule.lie_mem_lie (I := (⊤ : LieIdeal F LL)) (N := (⊤ : LieIdeal F LL))
    (LieSubmodule.mem_top (LL.mk (ev (P1 b)))) (LieSubmodule.mem_top (LL.mk (ev (P2 b))))
  rw [LL.lie_ev_ev, (T5 b).1] at h
  have := SMulMemClass.smul_mem (SL (P1 b) (P2 b))⁻¹ h
  rwa [smul_smul, inv_mul_cancel₀ (T5 b).2, one_smul] at this

end OMA_mo_332593_c2_aux

open OMA_mo_332593_c2_aux in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_332593_c2.main) := by
  intro h
  have hG := h F LL GG piL piL_surj piL_ker GG_simple LL_perfect (fun D => LL_inner D)
  exact deltaG_not_inner (hG deltaG)
