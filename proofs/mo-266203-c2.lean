import OMAStatements.S_mo_266203_c2
/-!
改编自 @connoranderson 的 mo-266203 证明（Apache-2.0）。
保留 Hadamard 界、加边行列式恒等式和 15 阶反例的验证。
新增任意阶的归一化、余子式极值与等号判据以及支配关系的双向刻画。
-/
namespace OMA.S_mo_266203_c2
open Matrix Finset

private def extremalGram {n : ℕ} (a : Matrix (Fin n) (Fin n) Bool) : Prop :=
  let H := border 1 (signCore a)
  H*Hᵀ = ((n+1 : ℕ):ℝ) • 1

lemma had_bound_index {ι : Type*} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℝ)
    (hn : 0 < Fintype.card ι) (hsign : ∀ i j, H i j=1 ∨ H i j= -1) :
    H.det^2 ≤ (Fintype.card ι : ℝ)^(Fintype.card ι) ∧
      (H.det^2=(Fintype.card ι : ℝ)^(Fintype.card ι) ↔
        H*Hᵀ=(Fintype.card ι : ℝ) • 1) := by
  classical
  let N := Fintype.card ι
  have hN : (0:ℝ)<N := by exact_mod_cast hn
  let G := H*Hᵀ
  have hg : G.PosSemidef := by simpa [G] using posSemidef_self_mul_conjTranspose H
  let e := hg.1.eigenvalues
  have he i : 0≤e i := hg.eigenvalues_nonneg i
  have hd : H.det^2=∏ i,e i := by
    calc H.det^2 = G.det := by simp [G,det_mul,pow_two]
         _ = _ := by simpa [e] using hg.1.det_eq_prod_eigenvalues
  have hdiag i : G i i=(N:ℝ) := by
    change (∑ j,H i j * H i j) = N
    have hsq j : H i j * H i j=1 := by rcases hsign i j with h|h <;> simp [h]
    simp [hsq,N]
  have hsum : ∑ i,e i=(N:ℝ)*N := by
    calc ∑ i,e i = G.trace := by simpa [e] using hg.1.trace_eq_sum_eigenvalues.symm
         _ = _ := by simp [Matrix.trace,Matrix.diag,hdiag,N]
  let w := fun _ : ι => (N:ℝ)⁻¹
  have hw i : 0 < w i := inv_pos.mpr hN
  have h1 : ∑ i,w i=1 := by simp [w,N, hN.ne' ]
  have hmean : ∑ i,w i * e i=(N:ℝ) := by
    simp only [w, ← Finset.mul_sum, hsum]
    field_simp
  have hgeom : (∏ i,e i ^ w i)=(H.det^2)^((N:ℝ)⁻¹) := by
    rw [hd]
    exact Real.finsetProd_rpow univ e (fun i _ => he i) _
  have hle := Real.geom_mean_le_arith_mean_weighted univ w e
    (fun i _ => (hw i).le) h1 (fun i _ => he i)
  rw [hgeom,hmean] at hle
  have hn0 := Nat.ne_of_gt hn
  constructor
  · have hpow := pow_le_pow_left₀ (Real.rpow_nonneg (sq_nonneg _) _) hle N
    rwa [Real.rpow_inv_natCast_pow (sq_nonneg _) hn0] at hpow
  constructor
  · intro h
    have hEq : ∏ i,e i ^ w i = ∑ i,w i * e i := by
      rw [hgeom,hmean,h,Real.pow_rpow_inv_natCast hN.le hn0]
    have heq := (Real.geom_mean_eq_arith_mean_weighted_iff_of_pos' univ w e
      (fun i _ => hw i) h1 (fun i _ => he i)).mp hEq
    have econ : e = fun _ => (N:ℝ) := funext fun i => (heq i (mem_univ i)).trans hmean
    have hspec : G = Unitary.conjStarAlgAut ℝ _ hg.1.eigenvectorUnitary (diagonal e) := by
      simpa [e] using hg.1.spectral_theorem
    have hsc : diagonal e=(N:ℝ) • (1 : Matrix ι ι ℝ) := by
      ext i j
      by_cases hij : i=j <;> simp [econ,hij]
    rw [hsc,map_smul,map_one] at hspec
    exact hspec
  · intro h
    simpa [det_mul,det_smul,pow_two] using congrArg Matrix.det h

end OMA.S_mo_266203_c2

namespace OMA.S_mo_266203_c2
open Matrix
private abbrev topIndex {n : ℕ} : Unit ⊕ Fin n := Sum.inl ()
private lemma top_minor {n : ℕ} (N : Matrix (Fin n) (Fin n) ℝ) :
    ((border 1 N).updateRow topIndex (Pi.single topIndex 1)).det = N.det := by
  have he : (border 1 N).updateRow topIndex (Pi.single topIndex 1) =
      Matrix.fromBlocks (1 : Matrix Unit Unit ℝ) 0 (Matrix.of fun _ _ => 1) N := by
    ext i j
    rcases i with _|i <;> rcases j with _|j <;>
      simp [border,topIndex,Matrix.updateRow,Function.update,Matrix.fromBlocks]
  rw [he,Matrix.det_fromBlocks_zero₁₂,Matrix.det_one,one_mul]
lemma border_det_affine {n : ℕ} (u : ℝ) (N : Matrix (Fin n) (Fin n) ℝ) :
    (border u N).det = (border 1 N).det + (u-1)*N.det := by
  let H := border 1 N
  let e : Unit ⊕ Fin n → ℝ := Pi.single topIndex 1
  have he : border u N = H.updateRow topIndex (H topIndex + (u-1) • e) := by
    ext i j
    rcases i with _|i <;> rcases j with _|j <;>
      simp [H,border,topIndex,e,Matrix.updateRow,Function.update,Matrix.fromBlocks]
  rw [he,Matrix.det_updateRow_add,Matrix.det_updateRow_smul,top_minor]
  simp [H]
lemma hadamard_minor {n : ℕ} (N : Matrix (Fin n) (Fin n) ℝ)
    (hH : border 1 N * (border 1 N)ᵀ = ((n+1:ℕ):ℝ) • 1) :
    N.det = (border 1 N).det/(n+1) := by
  let H := border 1 N
  have he : ((n+1:ℕ):ℝ) • H.adjugate = H.det • Hᵀ := by
    calc _ = H.adjugate * (((n+1:ℕ):ℝ) • 1) := by rw [Matrix.mul_smul,Matrix.mul_one]
         _ = H.adjugate * (H*Hᵀ) := by rw [hH]
         _ = _ := by rw [←Matrix.mul_assoc,Matrix.adjugate_mul,Matrix.smul_mul,Matrix.one_mul]
  have h := congrArg (fun M : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ => M topIndex topIndex) he
  change ((n+1:ℕ):ℝ)*H.adjugate topIndex topIndex=H.det*H topIndex topIndex at h
  rw [Matrix.adjugate_apply,top_minor] at h
  change ((n+1:ℕ):ℝ)*N.det=H.det*1 at h
  apply (eq_div_iff (by positivity)).mpr
  push_cast at h
  linarith
lemma value_det {n : ℕ} (x : ℝ) (a : Matrix (Fin n) (Fin n) Bool) (hx : 1<x) :
    |(value x a).det| = ((x-1)/2)^n / ((x-1)/(x+1)) * |(border ((x-1)/(x+1)) (signCore a)).det| := by
  let u := (x-1)/(x+1)
  have hu : 0<u := div_pos (sub_pos.mpr hx) (by linarith)
  let B : Matrix Unit (Fin n) ℝ := Matrix.of fun _ _ => u⁻¹
  let C : Matrix (Fin n) Unit ℝ := Matrix.of fun _ _ => 1
  let K := Matrix.fromBlocks (1 : Matrix Unit Unit ℝ) B C (signCore a)
  have hK : border u (signCore a) = K.updateRow topIndex (u • K topIndex) := by
    ext i j
    rcases i with _|i <;> rcases j with _|j <;>
      simp [border,K,B,C,topIndex,Matrix.updateRow,Function.update,Matrix.fromBlocks,hu.ne']
  have hdet : (border u (signCore a)).det=u*K.det := by
    rw [hK,Matrix.det_updateRow_smul]
    simp
  have hv : value x a = (-(x-1)/2) • (signCore a - C*B) := by
    ext i j
    change (if a i j then x else 1) = (-(x-1)/2)*((if a i j then -1 else 1)-(C*B) i j)
    rw [Matrix.mul_apply, Fintype.sum_unique]
    simp only [C,B,Matrix.of_apply,one_mul,u]
    split <;> field_simp [show x+1 ≠ 0 by linarith,show x-1 ≠ 0 by linarith] <;> ring
  change |(value x a).det| = ((x-1)/2)^n/u*|(border u (signCore a)).det|
  rw [hv,Matrix.det_smul,←Matrix.det_fromBlocks_one₁₁ B C (signCore a),hdet,abs_mul,abs_mul,
    abs_pow,abs_div,abs_neg,abs_of_pos (sub_pos.mpr hx),abs_of_pos hu]
  simp only [abs_of_pos (by norm_num : (0:ℝ)<2),Fintype.card_fin]
  change ((x-1)/2)^n*|K.det| = ((x-1)/2)^n/u*(u*|K.det|)
  field_simp
end OMA.S_mo_266203_c2

namespace OMA.S_mo_266203_c2
open Matrix Filter
theorem det_bound {n : ℕ} (a : Matrix (Fin n) (Fin n) Bool) :
    (border 1 (signCore a)).det^2 ≤ ((n+1:ℕ):ℝ)^(n+1) ∧
    ((border 1 (signCore a)).det^2 = ((n+1:ℕ):ℝ)^(n+1) ↔ extremalGram a) := by
  have hs (i j : Unit ⊕ Fin n) : border 1 (signCore a) i j = 1 ∨ border 1 (signCore a) i j = -1 := by
    cases i with
    | inl i => cases j <;> exact Or.inl rfl
    | inr i =>
      cases j with
      | inl j => exact Or.inl rfl
      | inr j => cases h : a i j <;> simp [border,signCore,fromBlocks,h]
  have hb := had_bound_index (border 1 (signCore a)) (by simp) hs
  simpa [extremalGram,Nat.add_comm] using hb
private theorem affine_abs {n : ℕ} (hn : 0 < n) (x : ℝ) (a : Matrix (Fin n) (Fin n) Bool) (hx : 1<x) :
    |(value x a).det| = (x-1)^(n-1)/2^n *
      |(x+1)*(border 1 (signCore a)).det - 2*(signCore a).det| := by
  rw [value_det x a hx,border_det_affine]
  have hu : 0 < x+1 := by linarith
  have ht : 0 < x-1 := by linarith
  have eq₁ (D E : ℝ) : D + ((x-1)/(x+1)-1)*E = ((x+1)*D-2*E)/(x+1) := by
    field_simp
    ring
  have hpow : (x-1)^n=(x-1)^(n-1)*(x-1) := by rw [←pow_succ,show n-1+1=n by omega]
  rw [eq₁,abs_div,abs_of_pos hu,div_pow,hpow]
  field_simp
private theorem eventual_linear (a b c d : ℝ) (hab : |a| < |b|) :
    ∀ᶠ x : ℝ in atTop, |(x+1)*a-2*c| < |(x+1)*b-2*d| := by
  filter_upwards [eventually_gt_atTop (2*(|c|+|d|)/(|b|-|a|)),eventually_gt_atTop (1:ℝ)] with x hx hx1
  have hpos : 0 < x+1 := by linarith
  have h := (div_lt_iff₀ (sub_pos.mpr hab)).mp hx
  have h₁ := abs_sub_le ((x+1)*a) 0 (2*c)
  have h₂ := abs_add_le ((x+1)*b-2*d) (2*d)
  rw [sub_add_cancel] at h₂
  simp only [sub_zero,zero_sub,abs_neg,abs_mul,abs_of_pos hpos,abs_of_pos (by norm_num : (0:ℝ)<2)] at h₁ h₂
  linarith
end OMA.S_mo_266203_c2

namespace OMA.S_mo_266203_c2
open Matrix
private def masks : Fin 15 → ℕ :=
  ![21845,26214,30771,13176,7725,19230,11595,32640,10965,6630,1971,19704,25005,13470,21195]
def exampleCore : Matrix (Fin 15) (Fin 15) Bool := fun i j => (masks i).testBit j.val
private def rowFlip {n : ℕ} (a : Matrix (Fin n) (Fin n) Bool) : Prop :=
  ∃ i, ∀ j, j ≠ i → ∃ k, ∀ c, xor (a i c) (a j c) = a k c
private theorem rowFlip_transpose {n : ℕ} {a : Matrix (Fin n) (Fin n) Bool}
    (ha : rowFlip a) (hs : symmetrizable a) : rowFlip aᵀ := by
  obtain ⟨i,hi⟩ := ha
  obtain ⟨p,q,hpq⟩ := hs
  have swap (u v : Fin n) : a u v = a (p (q.symm v)) (q (p.symm u)) := by
    simpa using hpq (p.symm u) (q.symm v)
  refine ⟨q (p.symm i), ?_⟩
  intro j hj
  have hne : p (q.symm j) ≠ i := by
    intro he
    apply hj
    rw [←he]
    simp
  obtain ⟨k,hk⟩ := hi (p (q.symm j)) hne
  refine ⟨q (p.symm k),?_⟩
  intro c
  change xor (a c (q (p.symm i))) (a c j) = a c (q (p.symm k))
  rw [swap c (q (p.symm i)),swap c j,swap c (q (p.symm k))]
  simpa only [Equiv.symm_apply_apply,Equiv.apply_symm_apply] using hk (q (p.symm c))
private def signedExample : Matrix (Unit ⊕ Fin 15) (Unit ⊕ Fin 15) ℤ :=
  Matrix.fromBlocks (fun _ _ => 1) (fun _ _ => 1) (fun _ _ => 1)
    (fun i j => if exampleCore i j then -1 else 1)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checked_gram : ∀ i j, (∑ k, signedExample i k * signedExample j k) =
    (if i=j then 16 else 0) := by decide
theorem exampleGram : extremalGram exampleCore := by
  have he (i j : Unit ⊕ Fin 15) : border 1 (signCore exampleCore) i j = (signedExample i j : ℝ) := by
    cases i <;> cases j <;> simp [border,signedExample,signCore,fromBlocks]
  ext i j
  simp only [mul_apply,transpose_apply,he,Matrix.smul_apply,smul_eq_mul,one_apply]
  have hh := checked_gram i j
  by_cases hij : i=j
  · simp only [if_pos hij,mul_one] at hh ⊢
    exact_mod_cast hh
  · simp only [if_neg hij,mul_zero] at hh ⊢
    exact_mod_cast hh
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private def flipTest {n : ℕ} (a : Matrix (Fin n) (Fin n) Bool) : Bool :=
  (List.finRange n).any fun i => (List.finRange n).all fun j =>
    decide (i=j) || (List.finRange n).any fun k => (List.finRange n).all fun c =>
      (xor (a i c) (a j c) == a k c)
private theorem flipTest_correct {n : ℕ} (a : Matrix (Fin n) (Fin n) Bool) :
    flipTest a = true ↔ rowFlip a := by
  simp [flipTest,rowFlip,or_iff_not_imp_left,ne_comm]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem example_asymmetric : ¬ symmetrizable exampleCore := by
  have hr : rowFlip exampleCore := (flipTest_correct _).mp (by decide)
  have hc : ¬rowFlip exampleCoreᵀ := fun h =>
    (show flipTest exampleCoreᵀ ≠ true by decide) ((flipTest_correct _).mpr h)
  exact fun h => hc (rowFlip_transpose hr h)
end OMA.S_mo_266203_c2

namespace OMA.S_mo_266203_c2
open Matrix Filter Finset

variable {n : ℕ}
private abbrev Ix (n : ℕ) := Unit ⊕ Fin n
private abbrev Pattern (n : ℕ) := Matrix (Fin n) (Fin n) Bool
private abbrev frame (a : Pattern n) := border 1 (signCore a)

private lemma sign_abs {t : ℝ} : |t| = 1 ↔ t = 1 ∨ t = -1 :=
  abs_eq (by norm_num)

private lemma frame_sign (a : Pattern n) : isSign (frame a) := by
  intro i j
  rcases i with _|i <;> rcases j with _|j
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inl rfl
  · cases h : a i j <;> simp [frame,border,signCore,fromBlocks,h]

private lemma move_det (p q : Equiv.Perm (Ix n)) (L R : Ix n → ℝ)
    (hl : ∀ i, |L i| = 1) (hr : ∀ j, |R j| = 1) (B : SignedSpace n) :
    |(Matrix.of fun i j => L i * B (p i) (q j) * R j).det| = |B.det| := by
  have he : (Matrix.of fun i j => L i * B (p i) (q j) * R j) =
      diagonal L * ((B.submatrix p id).submatrix id q) * diagonal R := by
    ext i j
    rw [mul_diagonal, diagonal_mul]
    rfl
  have hu (s : ℤˣ) : |((s : ℤ) : ℝ)| = 1 := by
    rcases Int.units_eq_one_or s with rfl|rfl <;> norm_num
  rw [he,det_mul,det_mul,det_diagonal,det_diagonal,det_permute',det_permute]
  simp only [abs_mul,Finset.abs_prod,hl,hr,hu,Finset.prod_const_one,one_mul,mul_one]

/-- 把指定的行与列移到首位并调整符号，同时跟踪指定余子式。 -/
private lemma normalize_at (H : SignedSpace n) (hs : isSign H) (i j : Ix n) :
    ∃ a : Pattern n, frame a = normalizedAt H i j ∧ |(frame a).det| = |H.det| ∧
      |(signCore a).det| = |H.adjugate j i| := by
  classical
  let t : Ix n := topIndex
  let p := Equiv.swap t i
  let q := Equiv.swap t j
  have hp : p t = i := Equiv.swap_apply_left _ _
  have hq : q t = j := Equiv.swap_apply_left _ _
  let L := fun r => H (p r) j
  let R := fun c => H i j * H i (q c)
  have h (r c) := sign_abs.mpr (hs r c)
  have hl (r) : |L r| = 1 := h _ _
  have hr (c) : |R c| = 1 := by simp [R,abs_mul,h]
  let F := fun (B : SignedSpace n) => Matrix.of fun r c => L r * B (p r) (q c) * R c
  have hf (B) : |(F B).det| = |B.det| := move_det p q L R hl hr B
  have sq (r c) : H r c * H r c = 1 := by
    rcases hs r c with e|e <;> simp [e]
  have ht (c) : F H t c = 1 := by
    simp only [F,of_apply,L,R,hp,← mul_assoc]
    rw [mul_right_comm (H i j),sq,one_mul,sq]
  have ht' (r) : F H r t = 1 := by
    simp only [F,of_apply,L,R,hq,sq,one_mul]
  let a : Pattern n := fun r c => decide (F H (.inr r) (.inr c) = -1)
  have e : frame a = F H := by
    ext r c
    rcases r with _|r
    · cases c <;> exact (ht _).symm
    rcases c with _|c
    · exact (ht' _).symm
    have hu : |F H (.inr r) (.inr c)| = 1 := by
      simp only [F,of_apply,abs_mul,hl,hr,h,one_mul]
    change (if a r c then (-1:ℝ) else 1) = _
    rcases sign_abs.mp hu with eq|eq <;> norm_num [a,eq]
  refine ⟨a, e, e ▸ ?_, ?_⟩
  · exact hf H
  have ee : F (H.updateRow i (Pi.single j 1)) =
      (frame a).updateRow t ((L t * R t) • Pi.single t 1) := by
    rw [e]
    ext r c
    by_cases er : r = t
    · subst r
      by_cases ec : c = t
      · subst c
        simp [F,hp,hq]
      · have hne : q c ≠ j := fun hc => ec (q.injective (hc.trans hq.symm))
        simp [F,hp,Pi.single_eq_of_ne hne,Pi.single_eq_of_ne ec]
    · have hne : p r ≠ i := fun hc => er (p.injective (hc.trans hp.symm))
      simp [F,Matrix.updateRow,Function.update,er,hne]
  rw [adjugate_apply,← hf,ee,det_updateRow_smul,abs_mul,abs_mul,hl,hr,one_mul,one_mul]
  exact (congrArg abs (top_minor _)).symm

private lemma nonzero_frame (n : ℕ) : ∃ a : Pattern n, 0 < |(frame a).det| := by
  let a : Pattern n := fun i j => decide (i = j)
  let B : Matrix Unit (Fin n) ℝ := Matrix.of fun _ _ => 1
  let C : Matrix (Fin n) Unit ℝ := Matrix.of fun _ _ => 1
  have he : frame a = fromBlocks (1 : Matrix Unit Unit ℝ) B C (signCore a) := by
    ext i j
    cases i <;> cases j <;> simp [frame,border,fromBlocks,B,C]
  have hk : signCore a - C * B = (-2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext i j
    by_cases hij : i = j <;> simp [signCore,a,hij,mul_apply,C,B,one_apply]
    norm_num
  refine ⟨a, ?_⟩
  rw [he,det_fromBlocks_one₁₁,hk,det_smul,det_one,mul_one]
  exact abs_pos.mpr (pow_ne_zero _ (by norm_num))

private def Best (n : ℕ) (D m : ℝ) : Prop :=
  ∀ H : SignedSpace n, isSign H → |H.det| ≤ D ∧
    (|H.det| = D → ∀ i j, m ≤ |H.adjugate j i|)

private lemma choose_best (n : ℕ) :
    ∃ (D m : ℝ) (a : Pattern n), 0 < D ∧ 0 ≤ m ∧ Best n D m ∧
      |(frame a).det| = D ∧ |(signCore a).det| = m := by
  classical
  obtain ⟨b,hb⟩ := nonzero_frame n
  obtain ⟨c,_,hc⟩ := univ.exists_max_image (fun z : Pattern n => |(frame z).det|)
    ⟨b,mem_univ _⟩
  let D := |(frame c).det|
  let s := univ.filter fun z : Pattern n => |(frame z).det| = D
  obtain ⟨a,ha,hmin⟩ := s.exists_min_image (fun z => |(signCore z).det|)
    ⟨c,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  refine ⟨D,_,a,hb.trans_le (hc b (mem_univ _)),abs_nonneg (signCore a).det,?_,
    (mem_filter.mp ha).2,rfl⟩
  intro H hs
  constructor
  · obtain ⟨u,_,hu,_⟩ := normalize_at H hs topIndex topIndex
    exact hu ▸ hc u (mem_univ _)
  · intro he i j
    obtain ⟨u,_,hu,hj⟩ := normalize_at H hs i j
    rw [← hj]
    exact hmin u (mem_filter.mpr ⟨mem_univ _,hu.trans he⟩)

variable {D m : ℝ}

/-- 极值矩阵中，单个元素变号不会增大行列式的绝对值。 -/
private lemma flip_bound (hb : Best n D m) (H : SignedSpace n) (hs : isSign H)
    (hd : |H.det| = D) (i j : Ix n) :
    |H.det - 2*(H i j * H.adjugate j i)| ≤ |H.det| := by
  let B := H.updateRow i (H i + (-2 * H i j) • Pi.single j 1)
  have hB : isSign B := by
    intro r c
    by_cases hr : r = i
    · subst r
      by_cases hc : c = j
      · subst c
        rcases hs i j with e|e <;> norm_num [B,e]
      · simpa [B,Pi.single_eq_of_ne hc] using hs i c
    · simpa [B,Matrix.updateRow,Function.update,hr] using hs r c
  have he : B.det = H.det - 2*(H i j * H.adjugate j i) := by
    unfold B
    rw [det_updateRow_add,det_updateRow_smul,← adjugate_apply]
    simp
    ring
  rw [← he,hd]
  exact (hb B hB).1

private lemma orient {d e : ℝ} (h : |d - 2*e| ≤ |d|) :
    |d| * e = d * |e| ∧ |e| ≤ |d| := by
  rcases le_total 0 d with hd|hd
  · rw [abs_of_nonneg hd] at h ⊢
    obtain ⟨h1,h2⟩ := abs_le.mp h
    rw [abs_of_nonneg (show 0 ≤ e by linarith)]
    exact ⟨rfl,by linarith⟩
  · rw [abs_of_nonpos hd] at h ⊢
    obtain ⟨h1,h2⟩ := abs_le.mp h
    rw [abs_of_nonpos (show e ≤ 0 by linarith)]
    exact ⟨by ring,by linarith⟩

private lemma cofactor_sign (hb : Best n D m) (H : SignedSpace n) (hs : isSign H)
    (hd : |H.det| = D) (i j : Ix n) :
    D * (H i j * H.adjugate j i) = H.det * |H.adjugate j i| := by
  have he := (orient (flip_bound hb H hs hd i j)).1
  rwa [hd,abs_mul,sign_abs.mpr (hs i j),one_mul] at he

private lemma laplace_abs (hb : Best n D m) (hD : 0 < D)
    (H : SignedSpace n) (hs : isSign H) (hd : |H.det| = D) (i : Ix n) :
    (∑ j, |H.adjugate j i|) = D := by
  have hne : H.det ≠ 0 := abs_pos.mp (hd.symm ▸ hD)
  have hsum : ∑ j, H i j * H.adjugate j i = H.det := by
    rw [← mul_apply, mul_adjugate]
    simp
  apply mul_left_cancel₀ hne
  rw [Finset.mul_sum]
  simp_rw [← cofactor_sign hb H hs hd i]
  rw [← Finset.mul_sum,hsum,mul_comm]

private lemma sum_m (n : ℕ) (m : ℝ) :
    ∑ _j : Ix n, m = ((n:ℝ)+1)*m := by
  simp [Ix,add_comm]

private lemma minor_bound (hb : Best n D m) (hD : 0 < D)
    (H : SignedSpace n) (hs : isSign H) (hd : |H.det| = D) :
    ((n:ℝ)+1)*m ≤ D ∧
      (((n:ℝ)+1)*m = D → H * Hᵀ = ((n:ℝ)+1) • 1) := by
  have hmin := (hb H hs).2 hd
  constructor
  · calc
      _ = ∑ _j : Ix n, m := (sum_m n m).symm
      _ ≤ ∑ j, |H.adjugate j topIndex| := sum_le_sum fun j _ => hmin topIndex j
      _ = D := laplace_abs hb hD H hs hd topIndex
  intro he
  have hall (i j : Ix n) : |H.adjugate j i| = m := by
    apply le_antisymm _ (hmin i j)
    by_contra! hlt
    have hstrict : (∑ _k : Ix n, m) < ∑ k, |H.adjugate k i| :=
      sum_lt_sum (fun k _ => hmin i k) ⟨j,mem_univ _,hlt⟩
    rw [sum_m,he,laplace_abs hb hD H hs hd] at hstrict
    exact lt_irrefl _ hstrict
  have hne : H.det ≠ 0 := abs_pos.mp (hd.symm ▸ hD)
  have hm : m ≠ 0 := by
    intro hz
    rw [hz,mul_zero] at he
    exact hD.ne he
  have ha : ((n:ℝ)+1) • H.adjugate = H.det • Hᵀ := by
    ext j i
    change ((n:ℝ)+1) * H.adjugate j i = H.det * H i j
    have h := cofactor_sign hb H hs hd i j
    rw [hall,← he] at h
    apply mul_right_cancel₀ hm
    rcases hs i j with e|e <;> rw [e] at h ⊢
    · linear_combination h
    · linear_combination -h
  have hh : H.det • (H * Hᵀ) = H.det • (((n:ℝ)+1) • (1 : SignedSpace n)) := by
    rw [← Matrix.mul_smul,← ha,Matrix.mul_smul,mul_adjugate,smul_comm]
  ext i j
  exact mul_left_cancel₀ hne (congrArg (fun A : SignedSpace n => A i j) hh)

private lemma gram_of_best {a : Pattern n} (hb : Best n D m)
    (ha : |(frame a).det| = D)
    (hh : ∃ H : SignedSpace n, isSign H ∧ H * Hᵀ = ((n:ℝ)+1) • 1) :
    extremalGram a := by
  obtain ⟨H,hs,hg⟩ := hh
  have h := (had_bound_index H (by simp) hs).2
  simp only [Fintype.card_sum,Fintype.card_unit,Fintype.card_fin,
    Nat.add_comm 1 n,Nat.cast_add,Nat.cast_one] at h
  have he := h.mpr hg
  apply (det_bound a).2.mp
  refine le_antisymm (det_bound a).1 ?_
  push_cast
  rw [← he,sq_le_sq]
  exact (hb H hs).1.trans_eq ha.symm

private lemma gram_minor (a : Pattern n) (h : extremalGram a) :
    ((n:ℝ)+1) * |(signCore a).det| = |(frame a).det| := by
  rw [hadamard_minor _ h,abs_div,abs_of_pos (by positivity : (0:ℝ) < n+1)]
  field_simp

private lemma frame_flip (hb : Best n D m) (a : Pattern n) (ha : |(frame a).det| = D) :
    |(frame a).det - 2*(signCore a).det| ≤ |(frame a).det| := by
  have h := flip_bound hb _ (frame_sign a) ha topIndex topIndex
  rw [adjugate_apply,top_minor] at h
  change |(frame a).det - 2*(1*(signCore a).det)| ≤ _ at h
  rwa [one_mul] at h

private lemma line_abs {d e x : ℝ} (hd : 0 < |d|) (hx : 1 < x)
    (h : |d - 2*e| ≤ |d|) :
    |(x+1)*d - 2*e| = (x+1)*|d| - 2*|e| := by
  obtain ⟨ho,he⟩ := orient h
  have hp : 0 < (x+1)*|d| - 2*|e| := by nlinarith
  have eq : |d| * ((x+1)*d - 2*e) = d * ((x+1)*|d| - 2*|e|) := by
    linear_combination -2*ho
  have ha := congrArg abs eq
  rw [abs_mul,abs_abs,abs_mul d,abs_of_pos hp] at ha
  exact mul_left_cancel₀ hd.ne' ha

private lemma max_line (hn : 0 < n) (hb : Best n D m) (hD : 0 < D)
    (a : Pattern n) (ha : |(frame a).det| = D) {x : ℝ} (hx : 1 < x) :
    |(value x a).det| = (x-1)^(n-1)/2^n * ((x+1)*D - 2*|(signCore a).det|) := by
  rw [affine_abs hn x a hx,line_abs (ha.symm ▸ hD) hx (frame_flip hb a ha),ha]

private lemma frame_min (hb : Best n D m) (a : Pattern n) (ha : |(frame a).det| = D) :
    m ≤ |(signCore a).det| := by
  have h := (hb _ (frame_sign a)).2 ha topIndex topIndex
  rwa [adjugate_apply,top_minor] at h

private lemma compare_all (hn : 0 < n) (hb : Best n D m) (hD : 0 < D)
    (a : Pattern n) (ha : |(frame a).det| = D) (hm : |(signCore a).det| = m) :
    ∀ᶠ x : ℝ in atTop, ∀ b : Pattern n,
      |(value x b).det| ≤ |(value x a).det| ∧
      (|(value x b).det| = |(value x a).det| ↔
        |(frame b).det| = D ∧ |(signCore b).det| = m) := by
  classical
  apply Filter.eventually_all.mpr
  intro b
  rcases ((hb _ (frame_sign b)).1).lt_or_eq with hlt|he
  · have hlt' := hlt.trans_eq ha.symm
    filter_upwards [eventual_linear _ _ (signCore b).det (signCore a).det hlt',
      eventually_gt_atTop (1:ℝ)] with x hx hx1
    rw [affine_abs hn x b hx1,affine_abs hn x a hx1]
    have hp : 0 < (x-1)^(n-1)/(2:ℝ)^n := by positivity
    have hstrict := mul_lt_mul_of_pos_left hx hp
    exact ⟨hstrict.le,iff_of_false hstrict.ne fun h => hlt.ne h.1⟩
  · filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
    rw [max_line hn hb hD a ha hx,max_line hn hb hD b he hx,hm]
    have hp : 0 < (x-1)^(n-1)/(2:ℝ)^n := by positivity
    rw [mul_le_mul_iff_right₀ hp,mul_right_inj' hp.ne',and_iff_right he]
    exact ⟨by linarith [frame_min hb b he],by constructor <;> intro h <;> linarith⟩

private lemma char_dominant (hn : 0 < n) (hb : Best n D m) (hD : 0 < D)
    (a : Pattern n) (ha : |(frame a).det| = D) (hm : |(signCore a).det| = m)
    (b : Pattern n) :
    dominant b ↔ |(frame b).det| = D ∧ |(signCore b).det| = m := by
  have hr (c : Pattern n) (hc : |(frame c).det| = D) : fullRank c := by
    have he := (orient (frame_flip hb c hc)).2
    rw [hc] at he
    refine ⟨2,abs_pos.mp ?_⟩
    rw [max_line hn hb hD c hc (by norm_num)]
    apply mul_pos (by positivity)
    linarith
  constructor
  · rintro ⟨_,hd⟩
    obtain ⟨x,hx,hy⟩ := (hd.and (compare_all hn hb hD a ha hm)).exists
    exact (hy b).2.mp (le_antisymm (hy b).1 (hx a (hr a ha)))
  · rintro ⟨hb₁,hb₂⟩
    refine ⟨hr b hb₁,?_⟩
    filter_upwards [compare_all hn hb hD b hb₁ hb₂] with x hx
    exact fun c _ => (hx c).1

private lemma hadamard_wins (hn : 0 < n) (a : Pattern n)
    (hg : extremalGram a) : dominant a := by
  obtain ⟨D,m,b,hD,_,hb,hd,hm⟩ := choose_best n
  have hbg := gram_of_best hb hd ⟨frame a,frame_sign a,by
    simpa [extremalGram,frame] using hg⟩
  have he : |(frame a).det| = D := by
    rw [← hd,← sq_eq_sq_iff_abs_eq_abs]
    exact ((det_bound a).2.mpr hg).trans ((det_bound b).2.mpr hbg).symm
  apply (char_dominant hn hb hD b hd hm a).mpr
  refine ⟨he,?_⟩
  apply mul_left_cancel₀ (show (n:ℝ)+1 ≠ 0 by positivity)
  rw [gram_minor a hg,← hm,gram_minor b hbg,he,hd]
end OMA.S_mo_266203_c2

open OMA.S_mo_266203_c2 Matrix

theorem OMA.solution : type_of% @OMA.S_mo_266203_c2.main := by
  refine ⟨fun _ H hs i j => normalize_at H hs i j, ?_,
    exampleCore,hadamard_wins (by decide) exampleCore exampleGram,example_asymmetric⟩
  intro n hn
  obtain ⟨D,m,a,hD,hm,hb,ha,he⟩ := choose_best n
  have hc := char_dominant hn hb hD a ha he
  have hl := minor_bound hb hD _ (frame_sign a) ha
  refine ⟨D,m,hD,hm,hb,⟨a,(hc a).mpr ⟨ha,he⟩⟩,?_,hl.1,?_,?_⟩
  · intro b
    refine ⟨hc b,?_⟩
    intro h x hx
    obtain ⟨hd,hmin⟩ := (hc b).mp h
    rw [max_line hn hb hD b hd hx,hmin]
    ring
  · exact fun h => ⟨frame a,frame_sign a,hl.2 h⟩
  · intro h
    rw [← he,gram_minor a (gram_of_best hb ha h),ha]

