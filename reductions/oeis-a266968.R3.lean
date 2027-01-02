import OMAStatements.S_oeis_a266968

/-!
# Binary lifting of the A266968 representation count

-- Credit: @djinyus
-- Source: https://oeis.org/A266968
-- Source: https://lefttosolve.com/p/oeis-a266968 (note 521465)
-- Credit: @perturbedmuffin (triangular permutation modulo powers of two)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a266968.R2.lean
-- Credit: @retiredrats (finite range, fibre and small-case argument)

Take B = 2^k with B² ≤ n < 4B². For each triple of powers individually
at most n there are two positive indices w ≤ 2B giving the right
residue modulo B. Refine the modulus by doubling, charging only
levels with fewer than half the previous candidates. At modulus
16B² every remaining congruence is an equality.
-/

namespace OMA.R_oeis_a266968_R3
open Finset OMA.S_oeis_a266968

-- uses note #521465
private theorem no_collision (k a b : ℕ) (hab : a < b) (hb : b < 2 ^ k)
    (h : a * (a + 1) / 2 ≡ b * (b + 1) / 2 [MOD 2 ^ k]) : False := by
  have h' := h.mul_right' 2
  rw [Nat.div_mul_cancel (Nat.two_dvd_mul_add_one a),
    Nat.div_mul_cancel (Nat.two_dvd_mul_add_one b), ← pow_succ] at h'
  have hab' : a * (a + 1) ≤ b * (b + 1) := Nat.mul_le_mul hab.le (by omega)
  have hd := (Nat.modEq_iff_dvd' hab').mp h'
  have hf : b * (b + 1) - a * (a + 1) = (b - a) * (a + b + 1) := by
    have hsum := Nat.sub_add_cancel hab.le
    have hprod := Nat.sub_add_cancel hab'
    nlinarith [congrArg (fun t : ℕ => t * (a + b + 1)) hsum]
  rw [hf] at hd
  have hsize : a + b + 1 < 2 ^ (k + 1) := by rw [pow_succ]; omega
  by_cases hp : Odd (a + b + 1)
  · have cop := hp.coprime_two_left.pow_left (k + 1)
    have d : 2 ^ (k + 1) ∣ b - a := cop.dvd_of_dvd_mul_right hd
    have hle := Nat.le_of_dvd (by omega : 0 < b - a) d
    omega
  · have hp' : Odd (b - a) := by
      rw [Nat.odd_iff] at hp ⊢
      omega
    have cop := hp'.coprime_two_left.pow_left (k + 1)
    have d : 2 ^ (k + 1) ∣ a + b + 1 := cop.dvd_of_dvd_mul_left hd
    exact (Nat.not_le_of_lt hsize) (Nat.le_of_dvd (by omega) d)

/-- The first `2^k` triangular numbers represent every residue modulo `2^k`. -/
theorem triangular_residue (k r : ℕ) (hr : r < 2 ^ k) :
    ∃ w < 2 ^ k, w * (w + 1) / 2 % (2 ^ k) = r := by
  have hpos : 0 < (2 : ℕ) ^ k := by positivity
  let f : Fin (2 ^ k) → Fin (2 ^ k) := fun w =>
    ⟨w.val * (w.val + 1) / 2 % (2 ^ k), Nat.mod_lt _ hpos⟩
  have hinj : Function.Injective f := by
    intro a b heq
    have h : a.val * (a.val + 1) / 2 ≡ b.val * (b.val + 1) / 2 [MOD 2 ^ k] :=
      congrArg Fin.val heq
    rcases lt_trichotomy a.val b.val with hlt | he | hgt
    · exact (no_collision k _ _ hlt b.isLt h).elim
    · exact Fin.ext he
    · exact (no_collision k _ _ hgt a.isLt h.symm).elim
  obtain ⟨w, hw⟩ := Finite.surjective_of_injective hinj ⟨r, hr⟩
  exact ⟨w.val, w.isLt, congrArg Fin.val hw⟩

theorem reflected {B i : ℕ} (hi : i < B) :
    ∃ j ∈ Icc B (2*B-1), j*(j+1)/2 ≡ i*(i+1)/2 [MOD B] := by
  let j := 2*B-1-i
  have hj : j+i+1 = 2*B := by unfold j; omega
  have h : j*(j+1)/2 = i*(i+1)/2 + (j-i)*B := by
    have e : j*(j+1) = i*(i+1) + 2*((j-i)*B) := by
      have u : j-i+i = j := by omega
      nlinarith [congrArg (fun z : ℕ => z*B) u,congrArg (fun z : ℕ => z*j) hj,
        congrArg (fun z : ℕ => z*i) hj]
    omega
  refine ⟨j,mem_Icc.mpr (by omega),?_⟩
  rw [h]
  exact Nat.ModEq.symm ((Nat.modEq_iff_dvd' (Nat.le_add_right _ _)).mpr (by simp))

theorem double_residue (n s k : ℕ) :
    let B := 2^k
    2 ≤ ((Icc 1 (2*B)).filter fun w => (s+w*(w+1)/2)%B = n%B).card := by
  intro B
  have pos : 0 < B := by unfold B; positivity
  let r := n%B+B-s%B
  obtain ⟨i,hi,ei⟩ := triangular_residue k (r%B) (Nat.mod_lt _ pos)
  change i < B at hi
  change i*(i+1)/2 ≡ r [MOD B] at ei
  have eq : s+r ≡ n [MOD B] := by
    have le := Nat.mod_lt s pos
    have h : s%B+r = n%B+B := by unfold r; omega
    change (s+r)%B = n%B
    rw [← Nat.mod_add_mod s B r, h, Nat.add_mod_right,Nat.mod_mod]
  have ok := (ei.add_left s).trans eq
  obtain ⟨j,hj,ej⟩ := reflected hi
  obtain ⟨l,u⟩ := mem_Icc.mp hj
  have sj := ((ej.add_left s).trans ok)
  have both : ∃ t ∈ Icc 1 (2*B), t ≠ j ∧ s+t*(t+1)/2 ≡ n [MOD B] := by
    by_cases h : i = 0
    · subst i
      refine ⟨2*B,mem_Icc.mpr (by omega),by omega,?_⟩
      simp only [zero_mul,Nat.zero_div,add_zero] at ok
      rw [Nat.mul_assoc,Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
      exact Nat.ModEq.trans (Nat.ModEq.symm
        ((Nat.modEq_iff_dvd' (Nat.le_add_right _ _)).mpr (by simp))) ok
    · exact ⟨i,mem_Icc.mpr (by omega),by omega,ok⟩
  obtain ⟨t,mt,ne,ot⟩ := both
  apply one_lt_card.mpr
  exact ⟨t,mem_filter.mpr ⟨mt,ot⟩,j,mem_filter.mpr ⟨mem_Icc.mpr (by omega),sj⟩,ne⟩

theorem start (n k : ℕ) (T : Finset (ℕ × ℕ × ℕ)) :
    let B := 2^k
    2*T.card ≤ ((T ×ˢ Icc 1 (2*B)).filter fun u =>
      (u.1.1^5 + u.1.2.1^4 + u.1.2.2^3 + u.2*(u.2+1)/2) % B = n % B).card := by
  intro B
  let f := fun t : ℕ × ℕ × ℕ => t.1^5 + t.2.1^4 + t.2.2^3
  let good := fun (t : ℕ × ℕ × ℕ) (w : ℕ) => (f t + w*(w+1)/2)%B = n%B
  calc
    _ = ∑ _t ∈ T, 2 := by simp [mul_comm]
    _ ≤ ∑ t ∈ T, ((Icc 1 (2*B)).filter (good t)).card :=
      sum_le_sum fun t _ => double_residue n (f t) k
    _ = _ := by
      have count {α : Type} (S : Finset α) (p : α → Prop) [DecidablePred p] :
          (S.filter p).card = ∑ x ∈ S, if p x then 1 else 0 := by simp
      simp only [count,good,f]
      rw [sum_product]

theorem budget (F : ℕ → ℕ) (m : ℕ) :
    F 0 ≤ 2^m * F m + ∑ i ∈ range m, 2^i * (F i - 2*F (i+1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,pow_succ]
    have h := Nat.mul_le_mul_left (2^m) (show F m ≤ 2*F (m+1)+(F m-2*F (m+1)) by omega)
    rw [mul_add,← mul_assoc] at h
    omega

theorem finite_fibre (n : ℕ) :
    {t : ℕ × ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2.1 t.2.2.2}.Finite := by
  refine ((Set.finite_Iic n).prod ((Set.finite_Iic n).prod
    ((Set.finite_Iic n).prod (Set.finite_Iic n)))).subset ?_
  rintro ⟨x,y,z,w⟩ ⟨hz,hw,e⟩
  dsimp only at hz hw e
  have h1 := Nat.le_self_pow (by decide : 5 ≠ 0) x
  have h2 := Nat.le_self_pow (by decide : 4 ≠ 0) y
  have h3 := Nat.le_self_pow (by decide : 3 ≠ 0) z
  have h4 : w ≤ w*(w+1)/2 :=
    (Nat.le_div_iff_mul_le (by decide)).mpr (Nat.mul_le_mul_left _ (by omega))
  exact ⟨by change x ≤ n;omega,by change y ≤ n;omega,
    by change z ≤ n;omega,by change w ≤ n;omega⟩

theorem double {n : ℕ} {u v : ℕ × ℕ × ℕ × ℕ} (ne : u ≠ v)
    (p : P n u.1 u.2.1 u.2.2.1 u.2.2.2)
    (q : P n v.1 v.2.1 v.2.2.1 v.2.2.2) : 1 < a n :=
  (Set.one_lt_ncard (finite_fibre n)).mpr ⟨u,p,v,q,ne⟩

def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n < 8388608 →
    (∃ x y z w : ℕ, P n x y z w) ∧
    (n ∉ ([2,6,7,14,21,22,26,41,51,184,189,206,225,229,526,708] : List ℕ) →
      ∃ u v : ℕ × ℕ × ℕ × ℕ, u ≠ v ∧ P n u.1 u.2.1 u.2.2.1 u.2.2.2 ∧
        P n v.1 v.2.1 v.2.2.1 v.2.2.2)

/-- Loss on the first half of the refinements, with room for one final tuple. -/
def H2 : Prop :=
  ∀ n k : ℕ, 8388608 ≤ n →
    let B := 2^k
    let T := (((range (n+1)).product ((range (n+1)).product (Icc 1 n))).filter
      fun t => t.1^5 ≤ n ∧ t.2.1^4 ≤ n ∧ t.2.2^3 ≤ n)
    let F := fun i : ℕ => ((T.product (Icc 1 (2*B))).filter fun u =>
      (u.1.1^5 + u.1.2.1^4 + u.1.2.2^3 + u.2*(u.2+1)/2) % (B*2^i) = n % (B*2^i)).card
    B^2 ≤ n → n < 4*B^2 →
    2*(16*B + ∑ i ∈ range (k/2), 2^i * (F i - 2*F (i+1))) < T.card

/-- Loss on the remaining refinements. -/
def H3 : Prop :=
  ∀ n k : ℕ, 8388608 ≤ n →
    let B := 2^k
    let T := (((range (n+1)).product ((range (n+1)).product (Icc 1 n))).filter
      fun t => t.1^5 ≤ n ∧ t.2.1^4 ≤ n ∧ t.2.2^3 ≤ n)
    let F := fun i : ℕ => ((T.product (Icc 1 (2*B))).filter fun u =>
      (u.1.1^5 + u.1.2.1^4 + u.1.2.2^3 + u.2*(u.2+1)/2) % (B*2^i) = n % (B*2^i)).card
    B^2 ≤ n → n < 4*B^2 →
    2*(∑ i ∈ Ico (k/2) (k+4), 2^i * (F i - 2*F (i+1))) ≤ 3*T.card

theorem many (early : H2) (late : H3) (n : ℕ) (large : 8388608 ≤ n) : 1 < a n := by
  let k := Nat.log 4 n
  let B : ℕ := 2^k
  have pow : B^2 = 4^k := by
    unfold B
    rw [← pow_mul,mul_comm k,pow_mul]
    rfl
  have lo : B^2 ≤ n := by rw [pow]; exact Nat.pow_log_le_self 4 (by omega)
  have hi : n < 4*B^2 := by
    rw [pow,mul_comm,← pow_succ]
    exact Nat.lt_pow_succ_log_self (by decide) _
  let T := (((range (n+1)).product ((range (n+1)).product (Icc 1 n))).filter
    fun t => t.1^5 ≤ n ∧ t.2.1^4 ≤ n ∧ t.2.2^3 ≤ n)
  let U := fun i : ℕ => (T.product (Icc 1 (2*B))).filter fun u =>
    (u.1.1^5 + u.1.2.1^4 + u.1.2.2^3 + u.2*(u.2+1)/2) % (B*2^i) = n % (B*2^i)
  let F := fun i => (U i).card
  have st : 2*T.card ≤ F 0 := by
    simp only [F,U,pow_zero,mul_one]
    exact start n k T
  have e : 2*(16*B + ∑ i ∈ range (k/2), 2^i * (F i - 2*F (i+1))) < T.card :=
    early n k large lo hi
  have l : 2*(∑ i ∈ Ico (k/2) (k+4), 2^i * (F i - 2*F (i+1))) ≤ 3*T.card :=
    late n k large lo hi
  have scale : 2^(k+4) = 16*B := by rw [pow_add,mul_comm]; rfl
  have card : 1 < (U (k+4)).card := by
    have ub := budget F (k+4)
    rw [← sum_range_add_sum_Ico _ (by omega : k/2 ≤ k+4),scale] at ub
    change 1 < F (k+4)
    by_contra! h
    have := Nat.mul_le_mul_left (16*B) h
    omega
  have exact_hit (v) (hv : v ∈ U (k+4)) : P n v.1.1 v.1.2.1 v.1.2.2 v.2 := by
    obtain ⟨prod,congr⟩ := mem_filter.mp hv
    obtain ⟨tr,w⟩ := mem_product.mp prod
    obtain ⟨ww,wu⟩ := mem_Icc.mp w
    obtain ⟨tr,x,y,z⟩ := mem_filter.mp tr
    have zz := (mem_Icc.mp (mem_product.mp (mem_product.mp tr).2).2).1
    refine ⟨zz,ww,?_⟩
    have bound : v.2*(v.2+1) ≤ 6*B^2 := by
      have h := Nat.mul_le_mul wu (Nat.add_le_add_right wu 1)
      have : 0 < B := by unfold B; positivity
      nlinarith
    rw [scale,show B*(16*B) = 16*B^2 by ring,
      Nat.mod_eq_of_lt (by omega : v.1.1^5 + v.1.2.1^4 + v.1.2.2^3 + v.2*(v.2+1)/2 < 16*B^2),
      Nat.mod_eq_of_lt (by omega : n < 16*B^2)] at congr
    exact congr
  obtain ⟨u,hu,v,hv,ne⟩ := one_lt_card.mp card
  apply double (u := (u.1.1,u.1.2.1,u.1.2.2,u.2)) (v := (v.1.1,v.1.2.1,v.1.2.2,v.2))
    _ (exact_hit u hu) (exact_hit v hv)
  simpa only [ne_eq,Prod.ext_iff,and_assoc] using ne

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a266968.main := by
  intro small early late n
  by_cases upper : 8388608 ≤ n
  · have h := many early late n upper
    exact ⟨fun _ => by omega,fun e => by omega⟩
  by_cases lo : 1 < n
  · obtain ⟨⟨x,y,z,w,p⟩,extra⟩ := small n lo (by omega)
    refine ⟨fun _ => (Set.ncard_pos (finite_fibre n)).mpr ⟨(x,y,z,w),p⟩,?_⟩
    intro eq
    by_contra bad
    obtain ⟨u,v,d,h1,h2⟩ := extra (by simpa using bad)
    have := double d h1 h2
    omega
  refine ⟨fun e => (lo e).elim,?_⟩
  intro eq
  obtain ⟨⟨x,y,z,w⟩,hz,hw,e⟩ := (Set.ncard_pos (finite_fibre n)).mp
    (show 0 < a n by omega)
  dsimp only at hz hw e
  have ht : w ≤ w*(w+1)/2 :=
    (Nat.le_div_iff_mul_le (by decide)).mpr (Nat.mul_le_mul_left _ (by omega))
  have : 0 < z^3 := pow_pos hz _
  omega

end OMA.R_oeis_a266968_R3
