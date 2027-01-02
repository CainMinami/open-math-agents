import OMAStatements.S_mo_469808_c2

namespace OMA.S_mo_469808_c2
open Real Cardinal
open Complex (I)

noncomputable section

private def phase (t : ℝ) := Complex.exp (2 * t * I)

private lemma phase_add (s t : ℝ) : phase (s + t) = phase s * phase t := by
  unfold phase
  rw [Complex.ofReal_add, mul_add, add_mul, Complex.exp_add]

private lemma phase_neg (s : ℝ) : phase (-s) = (phase s)⁻¹ := by
  simp [phase, Complex.exp_neg]

private def ga (d : ℕ) : GaussianInt := ⟨d, 1⟩
private def gb (d : ℕ) : GaussianInt := ⟨d, -1⟩
private abbrev C := GaussianInt.toComplex

private lemma phase_g {d : ℕ} (hd : 0 < d) :
    phase (gregory d) * C (gb d) = C (ga d) := by
  have hs : sin (gregory d) * d = cos (gregory d) := by
    have h := Real.tan_arctan (1 / (d : ℝ))
    rw [Real.tan_eq_sin_div_cos] at h
    simpa [gregory] using (div_eq_div_iff (Real.cos_arctan_pos _).ne'
      (show (d : ℝ) ≠ 0 by positivity)).mp h
  have hc : Complex.sin (gregory d) * d = Complex.cos (gregory d) := by
    exact_mod_cast congrArg Complex.ofReal hs
  have ha : C (ga d) = d + I := by
    change ((ga d : GaussianInt) : ℂ) = _
    simp [ga, GaussianInt.toComplex_def]
  have hb : C (gb d) = d - I := by
    change ((gb d : GaussianInt) : ℂ) = _
    simp [gb, GaussianInt.toComplex_def, sub_eq_add_neg]
  rw [ha, hb]
  apply mul_left_cancel₀ (Complex.exp_ne_zero (-↑(gregory d) * I))
  rw [← mul_assoc, phase, ← Complex.exp_add,
    show -↑(gregory d) * I + 2 * ↑(gregory d) * I = ↑(gregory d) * I by ring,
    Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
  linear_combination 2 * I * hc

variable {p : ℕ} [Fact p.Prime] (e : GaussianInt →+* ZMod p)

/- Angles whose phase is a quotient of two Gaussian integers both nonzero
   under the chosen reduction. -/
private def regular : AddSubgroup ℝ where
  carrier := {t | ∃ a b : GaussianInt, e a ≠ 0 ∧ e b ≠ 0 ∧ phase t * C b = C a}
  zero_mem' := ⟨1, 1, by simp, by simp, by simp [phase]⟩
  add_mem' := by
    rintro s t ⟨a,b,ha,hb,h⟩ ⟨c,d,hc,hd,k⟩
    refine ⟨a*c,b*d, by rw [map_mul]; exact mul_ne_zero ha hc,
      by rw [map_mul]; exact mul_ne_zero hb hd, ?_⟩
    rw [phase_add, map_mul, map_mul, ← h, ← k]
    ring
  neg_mem' := by
    rintro s ⟨a,b,ha,hb,h⟩
    refine ⟨b,a,hb,ha,?_⟩
    rw [phase_neg, ← h, inv_mul_cancel_left₀ (show phase s ≠ 0 from Complex.exp_ne_zero _)]

private lemma singular_nat {d m : ℕ} (hd : 0 < d) (hm : 0 < m)
    (ha : e (ga d) = 0) (hb : e (gb d) ≠ 0)
    (h : (m : ℝ) * gregory d ∈ regular e) : False := by
  obtain ⟨a,b,ha',_,he⟩ := h
  have hp : phase (↑m * gregory d) = phase (gregory d) ^ m := by
    unfold phase
    push_cast
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  have heq : a * gb d ^ m = ga d ^ m * b := by
    apply GaussianInt.toComplex_injective
    change C _ = C _
    rw [map_mul, map_mul, map_pow, map_pow, ← he, hp, ← phase_g hd, mul_pow]
    ring
  have := congrArg e heq
  rw [map_mul, map_mul, map_pow, map_pow, ha, zero_pow hm.ne', zero_mul] at this
  exact mul_ne_zero ha' (pow_ne_zero _ hb) this

private lemma singular {d : ℕ} (hd : 0 < d) (ha : e (ga d) = 0) (hb : e (gb d) ≠ 0)
    (m : ℤ) (h : (m : ℝ) * gregory d ∈ regular e) : m = 0 := by
  by_cases hm : m = 0
  · exact hm
  exfalso
  apply singular_nat e hd (Int.natAbs_pos.mpr hm) ha hb
  rw [show (m.natAbs : ℝ) = |(m : ℝ)| by rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]]
  rcases le_total 0 (m : ℝ) with ht | ht
  · rwa [abs_of_nonneg ht]
  · rw [abs_of_nonpos ht, neg_mul]
    exact (regular e).neg_mem h

private lemma prime_factor {y : ℕ} (hy : 1 < y) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ∣ y^2 + 1 := by
  rcases Nat.even_or_odd y with ⟨k,hk⟩ | ⟨k,hk⟩
  · obtain ⟨p,hp,h⟩ := Nat.exists_prime_and_dvd (show y^2 + 1 ≠ 1 by nlinarith)
    refine ⟨p,hp,?_,h⟩
    rintro rfl
    rw [hk, show (k+k)^2+1 = 2*(2*k^2)+1 by ring] at h
    omega
  · obtain ⟨p,hp,h⟩ := Nat.exists_prime_and_dvd (show 2*(k^2+k)+1 ≠ 1 by nlinarith)
    refine ⟨p,hp,?_,?_⟩
    · rintro rfl
      omega
    · rw [hk, show (2*k+1)^2+1 = 2*(2*(k^2+k)+1) by ring]
      exact dvd_mul_of_dvd_right h _

private lemma reduction {y : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hy : p ∣ y^2+1) :
    ∃ f : GaussianInt →+* ZMod p, f (ga y) = 0 ∧ f (gb y) ≠ 0 ∧
      ∀ d : ℕ, 0 < d → ¬ p ∣ d^2+1 → gregory d ∈ regular f := by
  have h : (y : ZMod p)^2 + 1 = 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).mpr hy
  let f : GaussianInt →+* ZMod p := Zsqrtd.lift (d := -1)
    ⟨-(y : ZMod p), by push_cast; linear_combination h⟩
  have fa (d : ℕ) : f (ga d) = (d : ZMod p) - y := by
    simp [f, ga, Zsqrtd.lift_apply_apply, sub_eq_add_neg]
  have fb (d : ℕ) : f (gb d) = (d : ZMod p) + y := by
    simp [f, gb, Zsqrtd.lift_apply_apply]
  refine ⟨f, by rw [fa, sub_self], ?_, ?_⟩
  · rw [fb, ← two_mul]
    apply mul_ne_zero
    · have hn : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) (by have := hp.two_le; omega)
      exact_mod_cast mt (ZMod.natCast_eq_zero_iff _ _).mp hn
    · intro he
      simp [he] at h
  · intro d hd hn
    have nz : f (ga d) * f (gb d) ≠ 0 := by
      rw [fa, fb, show ((d : ZMod p) - y) * (d + y) = d^2 + 1 by linear_combination -h]
      exact_mod_cast mt (ZMod.natCast_eq_zero_iff _ _).mp hn
    exact ⟨ga d, gb d, left_ne_zero_of_mul nz, right_ne_zero_of_mul nz, phase_g hd⟩


private lemma split_g {x y z : ℕ} (hx : 0 < x) (hy : x < y) (hz : y < z)
    (he : x * (y + z) + 1 = y*z) : gregory x = gregory y + gregory z := by
  have hx' : (0:ℝ) < x := by exact_mod_cast hx
  have hy' : (1:ℝ) < y := by exact_mod_cast (show 1 < y by omega)
  have hz' : (1:ℝ) < z := by exact_mod_cast (show 1 < z by omega)
  have he' : (x:ℝ) * (y + z) + 1 = y*z := by exact_mod_cast he
  have h : 1 / (y:ℝ) * (1 / z) < 1 := by
    rw [div_mul_div_comm, div_lt_iff₀ (by positivity)]
    nlinarith
  unfold gregory
  rw [Real.arctan_add h]
  congr 1
  apply (eq_div_iff (by linarith : 1 - 1 / (y:ℝ) * (1 / z) ≠ 0)).2
  field_simp
  nlinarith

private def stepDen (x : ℕ) := x^2+x+1

private lemma split_one {x : ℕ} (hx : 0 < x) :
    gregory x = gregory (x+1) + gregory (stepDen x) :=
  split_g hx (by omega) (by unfold stepDen; nlinarith) (by unfold stepDen; ring)

private structure Good (x : ℕ) (l : List ℕ) : Prop where
  pos : ∀ d ∈ x :: l, 0 < d
  ord : (x :: l).Pairwise (· > ·)
  total : ((x :: l).map gregory).sum = π / 4
  ind : Independent (x :: l)
  primes : ∀ d ∈ x :: l, ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ d^2+1 → p ∣ x^2+1

private lemma sum_regular (l : List ℕ) (c : ℕ → ℤ)
    (h : ∀ d ∈ l, gregory d ∈ regular e) :
    (l.map fun d => (c d : ℝ) * gregory d).sum ∈ regular e := by
  induction l with
  | nil => simp
  | cons d l ih =>
    rw [List.map_cons, List.sum_cons]
    apply (regular e).add_mem
    · simpa only [zsmul_eq_mul] using (regular e).zsmul_mem (h d (by simp)) (c d)
    · exact ih (fun a ha => h a (by simp [ha]))


/- If G(x) = G(y) + G(z), replace x by z,y. An odd prime of y²+1
   absent from x²+1 is absent from all old norms. Reducing i to -y
   therefore forces the coefficients of y and z in any relation to
   agree. The relation then descends to the old list. -/
private lemma extend {x y z : ℕ} {l : List ℕ} (g : Good x l) (hy : x < y) (hz : y < z)
    (hs : gregory x = gregory y + gregory z)
    (fresh : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ y^2+1 → ¬ p ∣ x^2+1)
    (carry : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ (x^2+1)*(y^2+1) → p ∣ z^2+1) :
    Good z (y :: l) := by
  have hx := g.pos x (by simp)
  obtain ⟨hl,ho⟩ := List.pairwise_cons.mp g.ord
  constructor
  · simp only [List.mem_cons, forall_eq_or_imp]
    exact ⟨by omega, by omega, fun d hd => g.pos d (by simp [hd])⟩
  · simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp]
    exact ⟨⟨hz,fun d hd => lt_trans (hl d hd) (hy.trans hz)⟩,
      (fun d hd => lt_trans (hl d hd) hy),ho⟩
  · have ht := g.total
    simp only [List.map_cons, List.sum_cons, hs] at ht ⊢
    linarith
  · intro c rel
    simp only [List.map_cons, List.sum_cons] at rel
    obtain ⟨q,hq,hq2,hqy⟩ := prime_factor (y := y) (by omega)
    let : Fact q.Prime := ⟨hq⟩
    obtain ⟨f,fa,fb,reg⟩ := reduction hq hq2 hqy
    have old (d : ℕ) (hd : d ∈ x :: l) : gregory d ∈ regular f :=
      reg d (g.pos d hd) (fun h => fresh q hq hq2 hqy (g.primes d hd q hq hq2 h))
    have eq : c y = c z := by
      apply sub_eq_zero.mp
      apply singular f (by omega : 0 < y) fa fb
      have a := (regular f).zsmul_mem (old x (by simp)) (c z)
      rw [zsmul_eq_mul] at a
      have b := sum_regular f l c (fun d hd => old d (by simp [hd]))
      rw [show ((c y - c z : ℤ) : ℝ) * gregory y =
          -((c z : ℝ) * gregory x + (l.map fun d => (c d : ℝ) * gregory d).sum) by
            rw [Int.cast_sub, hs]; linarith]
      exact (regular f).neg_mem ((regular f).add_mem a b)
    let u (d : ℕ) := if d = x then c z else c d
    have hu (d : ℕ) (hd : d ∈ l) : u d = c d := if_neg (ne_of_lt (hl d hd))
    have he : (l.map fun d => (u d : ℝ) * gregory d) =
        (l.map fun d => (c d : ℝ) * gregory d) :=
      List.map_inj_left.mpr fun d hd => by rw [hu d hd]
    have hzero := g.ind u (by
      rw [List.map_cons, List.sum_cons, he, show u x = c z from if_pos rfl, hs]
      rw [eq] at rel
      linarith)
    have hcz : c z = 0 := by simpa [u] using hzero x (by simp)
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact hcz
    rcases List.mem_cons.mp hd with rfl | hd
    · exact eq.trans hcz
    rw [← hu d hd]
    exact hzero d (by simp [hd])
  · intro d hd q hq h2 h
    rcases List.mem_cons.mp hd with rfl | hd
    · exact h
    apply carry q hq h2
    rcases List.mem_cons.mp hd with rfl | hd
    · exact dvd_mul_of_dvd_right h _
    · exact dvd_mul_of_dvd_left (g.primes d (by simp [hd]) q hq h2 h) _

private lemma stepA {x : ℕ} {l : List ℕ} (g : Good x l) (hm : x%5 = 3 ∨ x = 1) :
    Good (stepDen x) ((x+1) :: l) := by
  have hx := g.pos x (by simp)
  apply extend g (by omega) (by unfold stepDen; nlinarith) (split_one hx)
  · intro q hq _ hy h
    have hd : q ∣ 2*x+1 := by
      rw [show (x+1)^2+1 = x^2+1+(2*x+1) by ring] at hy
      exact (Nat.dvd_add_iff_right h).mpr hy
    have h5 : q ∣ 5 := by
      have he : 4*(x^2+1) + 2*(2*x+1) = (2*x+1)^2 + 5 := by ring
      have hh := he ▸ (dvd_add (dvd_mul_of_dvd_right h 4) (dvd_mul_of_dvd_right hd 2))
      exact (Nat.dvd_add_iff_right (dvd_pow hd (by decide : 2 ≠ 0))).mpr hh
    have : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h5
    subst q
    omega
  · intro q _ _ h
    rwa [show stepDen x ^ 2 + 1 = (x^2+1)*((x+1)^2+1) by unfold stepDen; ring]

private lemma stepB {x : ℕ} {l : List ℕ} (g : Good x l) (hx : 3 ≤ x) (ho : x%2 = 1) :
    Good ((x+1)^2 / 2) ((x+2) :: l) := by
  let z := (x+1)^2 / 2
  have he : 2*z = (x+1)^2 := by
    have : (x+1)^2 = 2*(2*(x/2+1)^2) := by
      rw [show x+1 = 2*(x/2+1) by omega]; ring
    unfold z
    omega
  have hz : x+2 < z := by nlinarith
  have hs := split_g (show 0 < x by omega) (by omega : x < x+2) hz (by nlinarith)
  apply extend g (by omega) hz hs
  · intro q hq hq2 hy h
    rw [show (x+2)^2+1 = x^2+1+4*(x+1) by ring] at hy
    have hd := (Nat.dvd_add_iff_right h).mpr hy
    have hn : ¬ q ∣ 4 := by
      intro hh
      exact hq2 ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 2)).mp
        (hq.dvd_of_dvd_pow (show q ∣ 2^2 from hh)))
    have ha := (hq.dvd_mul.mp hd).resolve_left hn
    have hb := dvd_add h (dvd_mul_of_dvd_right ha 2)
    rw [show x^2+1+2*(x+1) = (x+1)^2+2 by ring] at hb
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq (by decide)).mp
      ((Nat.dvd_add_iff_right (dvd_pow ha (by decide : 2 ≠ 0))).mpr hb))
  · intro q hq hq2 h
    rw [show (x^2+1)*((x+2)^2+1) = 2^2*(z^2+1) by
      rw [show 2^2*(z^2+1) = (2*z)^2+4 by ring, he]; ring] at h
    exact (hq.dvd_mul.mp h).resolve_left (fun hh =>
      hq2 ((Nat.prime_dvd_prime_iff_eq hq (by decide)).mp (hq.dvd_of_dvd_pow hh)))


private lemma g1 : gregory 1 = π / 4 := by simp [gregory, Real.arctan_one]

private lemma initial : Good 1 [] := by
  constructor
  · simp
  · simp
  · simp [g1]
  · intro c hc d hd
    simp [g1, Real.pi_ne_zero] at hc
    rw [show d = 1 by simpa using hd]
    exact hc
  · intro d hd
    rw [show d = 1 by simpa using hd]
    exact fun _ _ _ h => h

private def Branch (n : ℕ) :=
  {s : ℕ × List ℕ // Good s.1 s.2 ∧ s.2.length + 1 = n ∧
    3 ≤ s.1 ∧ s.1%5 = 3 ∧ s.1%2 = 1}

private lemma step_mod {x : ℕ} (h : x%5 = 3) : (stepDen x)%5 = 3 := by
  unfold stepDen
  simp [Nat.add_mod, Nat.pow_mod, h]

private lemma step_odd (x : ℕ) : (stepDen x)%2 = 1 := by
  unfold stepDen
  have h : x%2 = 0 ∨ x%2 = 1 := by omega
  rcases h with h | h <;> simp [Nat.add_mod, Nat.pow_mod, h]

private lemma half_mod {x : ℕ} (h : x%5 = 3) (ho : x%2 = 1) :
    ((x+1)^2 / 2)%5 = 3 := by
  have hx : (x+1)%10 = 4 := by omega
  have he : (x+1)^2%10 = 6 := by rw [Nat.pow_mod, hx]
  omega

/- For odd x congruent to 3 modulo 5, first split at either x+1 or x+2.
   A second split of the largest denominator restores odd parity. The
   first choice is recoverable from the parity of the third entry. -/
private def grow {n : ℕ} (s : Branch n × Bool) : Branch (n+2) :=
  let x := s.1.val.1
  let l := s.1.val.2
  let y := if s.2 then x+2 else x+1
  let z := if s.2 then (x+1)^2/2 else stepDen x
  ⟨(stepDen z, (z+1) :: y :: l), by
    obtain ⟨g,len,hx,hm,ho⟩ := s.1.property
    change Good x l at g
    change l.length + 1 = n at len
    change 3 ≤ x at hx
    change x%5 = 3 at hm
    change x%2 = 1 at ho
    have hz : Good z (y :: l) ∧ z%5 = 3 ∧ 3 ≤ z := by
      dsimp only [z,y]
      split
      · exact ⟨stepB g hx ho, half_mod hm ho, by have : 16 ≤ (x+1)^2 := (by nlinarith); omega⟩
      · exact ⟨stepA g (.inl hm), step_mod hm, by unfold stepDen; nlinarith⟩
    exact ⟨stepA hz.1 (.inl hz.2.1), by simp [len],
      by change 3 ≤ stepDen z; unfold stepDen; nlinarith [hz.2.2],
      step_mod hz.2.1, step_odd _⟩⟩

private lemma grow_inj (n : ℕ) : Function.Injective (grow (n := n)) := by
  rintro ⟨⟨⟨x,l⟩,hx⟩,a⟩ ⟨⟨⟨y,k⟩,hy⟩,b⟩ h
  have h1 : x%2 = 1 := hx.2.2.2.2
  have h2 : y%2 = 1 := hy.2.2.2.2
  have eq := congrArg (fun s : Branch (n+2) => s.val.2.tail) h
  cases a <;> cases b <;> simp [grow] at eq <;> try omega
  all_goals
    have : x = y := by omega
    subst y
    obtain ⟨_,rfl⟩ := eq
    rfl

private lemma branching (n : ℕ) : ↑(2^(n/2) : ℕ) ≤ #(Branch (n+2)) := by
  have g : Good 3 [2] := stepA initial (.inr rfl)
  induction n using Nat.twoStepInduction with
  | zero =>
    let s : Branch 2 := ⟨(3,[2]), g, rfl, by decide, rfl, rfl⟩
    have : Nonempty (Branch 2) := ⟨s⟩
    simpa using (Cardinal.one_le_iff_ne_zero.mpr (Cardinal.mk_ne_zero_iff.mpr this))
  | one =>
    let s : Branch 3 := ⟨(13,[4,2]), stepA g (.inl rfl), rfl, by decide, rfl, rfl⟩
    have : Nonempty (Branch 3) := ⟨s⟩
    simpa using (Cardinal.one_le_iff_ne_zero.mpr (Cardinal.mk_ne_zero_iff.mpr this))
  | more n ih _ =>
    have ht := Cardinal.mk_le_of_injective (grow_inj (n+2))
    rw [Cardinal.mk_prod, Cardinal.mk_fintype Bool, Fintype.card_bool, Cardinal.lift_id, Cardinal.lift_id] at ht
    rw [show (n+2)/2 = n/2+1 by omega, pow_succ, Nat.cast_mul]
    exact le_trans (mul_le_mul_left ih _) ht

private def toUnit {x : ℕ} {l : List ℕ} (g : Good x l) {n : ℕ}
    (len : l.length + 1 = n) : IndependentUnits n :=
  ⟨⟨x :: l, len, g.ord.imp (fun h => le_of_lt h), g.pos, g.total⟩, g.ord, g.ind⟩

private lemma many (n : ℕ) (hn : 1 ≤ n) :
    (↑(2^((n-2)/2) : ℕ) : Cardinal) ≤ #(IndependentUnits n) := by
  by_cases h : n = 1
  · subst n
    have : Nonempty (IndependentUnits 1) := ⟨toUnit initial rfl⟩
    simpa using (Cardinal.one_le_iff_ne_zero.mpr (Cardinal.mk_ne_zero_iff.mpr this))
  let f : Branch (n-2+2) → IndependentUnits n :=
    fun s => toUnit s.property.1 (s.property.2.1.trans (by omega))
  apply le_trans (branching (n-2))
  apply Cardinal.mk_le_of_injective (f := f)
  rintro ⟨⟨x,l⟩,hx⟩ ⟨⟨y,k⟩,hy⟩ eq
  have he := congrArg (fun u : IndependentUnits n => u.val.val) eq
  change x :: l = y :: k at he
  obtain ⟨rfl,rfl⟩ := List.cons.inj he
  rfl


/- Read the denominators from smallest to largest. A positive residual
   arctan(a/b) forces the next denominator to be at most 2nb. -/
private lemma gpos {x : ℕ} (hx : 0 < x) : 0 < gregory x :=
  Real.arctan_pos.mpr (by positivity)

private lemma g_lower {b : ℕ} (hb : 0 < b) :
    1 / (2 * (b : ℝ)) ≤ gregory b := by
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hu : 1 / (b : ℝ) ≤ 1 := by rw [div_le_iff₀ (by positivity)]; linarith
  have hl : 0 ≤ 1 / (b : ℝ) := by positivity
  have hs : Real.sqrt (1 + (1 / (b:ℝ))^2) ≤ 2 := by
    rw [Real.sqrt_le_iff]
    constructor <;> nlinarith
  apply le_trans _ (Real.sin_le (gpos hb).le)
  unfold gregory
  rw [Real.sin_arctan, div_le_div_iff₀ (by positivity) (by positivity)]
  rw [one_mul, show 1 / (b:ℝ) * (2 * b) = 2 by field_simp]
  exact hs

private lemma head_bound {x a b : ℕ} {l : List ℕ}
    (hp : ∀ d ∈ x :: l, 0 < d) (ho : (x :: l).Pairwise (· ≤ ·))
    (hb : 0 < b) (ht : ((x :: l).map gregory).sum = arctan ((a:ℝ)/b)) :
    x ≤ 2 * (l.length+1) * b ∧ b ≤ a*x := by
  have hx := hp x (by simp)
  have ht' : gregory x ≤ arctan ((a:ℝ)/b) := by
    rw [← ht, List.map_cons, List.sum_cons]
    apply le_add_of_nonneg_right
    exact List.sum_nonneg fun t h => by
      obtain ⟨d,hd,rfl⟩ := List.mem_map.mp h
      exact (gpos (hp d (by simp [hd]))).le
  have hbax : b ≤ a*x := by
    have : (1:ℝ)/x ≤ (a:ℝ)/b := Real.arctan_le_arctan_iff.mp ht'
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul] at this
    exact_mod_cast this
  refine ⟨?_,hbax⟩
  have ha : (1:ℝ) ≤ a := by
    exact_mod_cast (show 1 ≤ a by by_contra! h; have : a = 0 := (by omega); simp [this] at hbax; omega)
  have small : gregory b ≤ arctan ((a:ℝ)/b) :=
    Real.arctan_mono (div_le_div_of_nonneg_right ha (by positivity))
  have big := ((x :: l).map gregory).sum_le_card_nsmul (1 / (x:ℝ)) (by
    intro t h
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp h
    have hxd : x ≤ d := by
      rcases List.mem_cons.mp hd with rfl | hd
      · exact le_rfl
      · exact (List.pairwise_cons.mp ho).1 d hd
    have hle : gregory d ≤ 1 / (d : ℝ) := by
      simpa [gregory] using Real.le_tan (gpos (hp d hd)).le (Real.arctan_lt_pi_div_two _)
    exact hle.trans (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hxd)))
  rw [ht, List.length_map, List.length_cons, nsmul_eq_mul, ← mul_div_assoc, mul_one] at big
  have hh := (g_lower hb).trans (small.trans big)
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul] at hh
  exact_mod_cast (show (x:ℝ) ≤ 2 * ↑(l.length+1) * (b:ℝ) by linarith)

private lemma residual {x a b : ℕ} (hx : 0 < x) (hb : 0 < b) (he : b ≤ a*x) :
    arctan ((a:ℝ)/b) - gregory x = arctan (↑(a*x-b) / (↑(b*x+a) : ℝ)) := by
  unfold gregory
  rw [sub_eq_add_neg, ← Real.arctan_neg, Real.arctan_add, Nat.cast_sub he]
  · push_cast
    congr 1
    have hh : 0 < 1 - (a:ℝ)/b * -(1/x) := by rw [mul_neg, sub_neg_eq_add]; positivity
    rw [div_eq_div_iff hh.ne' (by positivity)]
    field_simp
    ring
  · rw [mul_neg]
    exact lt_of_le_of_lt (neg_nonpos.mpr (by positivity)) zero_lt_one

/- At depth i keep (2n+1)b ≤ (2n+1)^(2^i). Subtracting G(x) changes
   the denominator of the residual tangent to bx+a, at most b(x+1). -/
private lemma denom_bound (n : ℕ) (l : List ℕ) (i a b : ℕ)
    (len : i + l.length = n) (hp : ∀ d ∈ l, 0 < d) (ho : l.Pairwise (· ≤ ·))
    (hb : 0 < b) (hab : a ≤ b) (ht : (l.map gregory).sum = arctan ((a:ℝ)/b))
    (hbnd : (2*n+1)*b ≤ (2*n+1)^(2^i)) :
    ∀ d ∈ l, d ≤ (2*n+1)^(2^n) := by
  induction l generalizing i a b with
  | nil => simp
  | cons x l ih =>
    rw [List.length_cons] at len
    have hx := hp x (by simp)
    obtain ⟨h1,h2⟩ := head_bound hp ho hb ht
    have h3 : x+1 ≤ (2*n+1)*b := by
      have h4 := Nat.mul_le_mul_right b (Nat.mul_le_mul_left 2 (show l.length+1 ≤ n by omega))
      nlinarith
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact (Nat.le_of_succ_le h3).trans (hbnd.trans
        (Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by decide) (by omega))))
    apply ih (i+1) (a*x-b) (b*x+a) (by omega) (fun t h => hp t (by simp [h]))
      (List.pairwise_cons.mp ho).2 (by positivity) _ _ _ d hd
    · have := Nat.mul_le_mul_right x hab
      omega
    · rw [← residual hx hb h2, ← ht, List.map_cons, List.sum_cons, add_sub_cancel_left]
    · rw [pow_succ 2 i, pow_mul]
      calc
        _ ≤ (2*n+1)*(b*(x+1)) := by rw [Nat.mul_add b, mul_one]; gcongr
        _ = (2*n+1)*b*(x+1) := by ring
        _ ≤ _ := by rw [sq]; exact Nat.mul_le_mul hbnd (h3.trans hbnd)

private lemma unit_upper (n : ℕ) :
    #(Units n) ≤ ↑(((2*n+1)^(2^n)+1)^n : ℕ) := by
  let B := (2*n+1)^(2^n)
  have bound (s : Units n) : ∀ d ∈ s.val, d ≤ B := by
    obtain ⟨l,hl,ho,hp,ht⟩ := s
    have h := denom_bound n l.reverse 0 1 1 (by simp [hl])
      (by simpa using hp) (List.pairwise_reverse.mpr ho) (by decide) le_rfl
      (by simp [List.map_reverse, ht, Real.arctan_one]) (by simp)
    simpa [B] using h
  let f : Units n → Fin n → Fin (B+1) := fun s i =>
    ⟨s.val[i.val]'(by rw [s.property.1]; exact i.isLt), Nat.lt_succ_of_le
      (bound s _ (List.getElem_mem _))⟩
  have hf : Function.Injective f := by
    intro s t eq
    apply Subtype.ext
    apply List.ext_getElem (s.property.1.trans t.property.1.symm)
    intro i hi _
    exact congrArg Fin.val (congrFun eq ⟨i,by rwa [← s.property.1]⟩)
  have := Cardinal.mk_le_of_injective hf
  rw [Cardinal.mk_fintype (Fin n → Fin (B+1)), Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at this
  exact this


private def pack {n : ℕ} (l : List ℕ) (c : ℕ → ℤ)
    (hl : l.length = n) (ho : l.Pairwise (· > ·)) (hp : ∀ d ∈ l, 0 < d)
    (hc : ∀ d ∈ l, c d ≠ 0)
    (ht : (l.map fun d => (c d : ℝ) * gregory d).sum = π/4) : Signed n :=
  ⟨(l, fun d => if d ∈ l then c d else 0), hl, ho, hp,
    fun d => by
      change (if d ∈ l then c d else 0) ≠ 0 ↔ d ∈ l
      by_cases h : d ∈ l
      · simp [h, hc d h]
      · simp [h],
    by
      change (l.map fun d => ((if d ∈ l then c d else 0 : ℤ) : ℝ) * gregory d).sum = _
      refine Eq.trans (congrArg List.sum (List.map_inj_left.mpr ?_)) ht
      intro d hd
      rw [if_pos hd]⟩

private def asSigned {n : ℕ} (u : IndependentUnits n) : Nondegenerate n :=
  ⟨pack u.val.val (fun _ => 1) u.val.property.1 u.property.1 u.val.property.2.2.1
    (by simp) (by simpa using u.val.property.2.2.2), u.property.2⟩

private lemma signed_le (n : ℕ) : #(Signed n) ≤ ℵ₀ := by
  let f : Signed n → List ℕ × List ℤ := fun s => (s.val.1, s.val.1.map s.val.2)
  refine le_trans (Cardinal.mk_le_of_injective (f := f) ?_) Cardinal.mk_le_aleph0
  rintro ⟨⟨l,c⟩,h⟩ ⟨⟨k,d⟩,g⟩ he
  obtain ⟨rfl,heq⟩ := Prod.mk.inj (show (l,l.map c) = (k,k.map d) from he)
  have cd : c = d := by
    funext x
    by_cases hx : x ∈ l
    · exact List.map_inj_left.mp heq x hx
    · have a : c x = 0 := not_ne_iff.mp (mt (h.2.2.2.1 x).mp hx)
      have b : d x = 0 := not_ne_iff.mp (mt (g.2.2.2.1 x).mp hx)
      exact a.trans b.symm
  subst d
  rfl


private lemma one_char (s : Signed 1) :
    s.val = ([1], fun d => if d = 1 then 1 else 0) := by
  obtain ⟨⟨l,c⟩,hl,_,hp,hc,ht⟩ := s
  change l.length = 1 at hl
  obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp hl
  change (∀ d, c d ≠ 0 ↔ d ∈ [x]) at hc
  have hx : 0 < x := hp x (by simp)
  change ([x].map fun d => (c d : ℝ) * gregory d).sum = π/4 at ht
  simp only [List.map_singleton, List.sum_singleton] at ht
  have hx1 : x = 1 := by
    by_contra hn
    obtain ⟨q,hq,h2,hd⟩ := prime_factor (y := x) (by omega)
    let : Fact q.Prime := ⟨hq⟩
    obtain ⟨f,ha,hb,hreg⟩ := reduction hq h2 hd
    apply (hc x).mpr (by simp)
    apply singular f hx ha hb
    rw [ht, ← g1]
    apply hreg 1 (by decide)
    exact fun h => h2 ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 2)).mp h)
  subst x
  have hc1 : c 1 = 1 := by
    have he : (c 1 : ℝ) = 1 := by
      apply mul_right_cancel₀ (gpos (by decide : 0 < 1)).ne'
      rw [ht, one_mul, g1]
    exact_mod_cast he
  change ([1],c) = _
  congr 1
  funext d
  by_cases h : d = 1
  · simp [h, hc1]
  · have : c d = 0 := not_ne_iff.mp (mt (hc d).mp (by simp [h]))
    simp [h,this]

private lemma signed_one : #(Signed 1) = 1 := by
  have : Subsingleton (Signed 1) := ⟨fun s t =>
    Subtype.ext ((one_char s).trans (one_char t).symm)⟩
  have : Nonempty (Signed 1) := ⟨(asSigned (toUnit initial rfl)).val⟩
  exact Cardinal.mk_eq_one _

private def twoForm (x y : ℕ) (a b : ℤ) (hx : 0 < x) (hy : x < y)
    (ha : a ≠ 0) (hb : b ≠ 0)
    (h : (a:ℝ) * gregory x + (b:ℝ) * gregory y = π/4) : Signed 2 :=
  pack [y,x] (fun d => if d = x then a else b) rfl
    (by simp [hy]) (by simp [hx, hx.trans hy]) (by simp [ha,hb,hy.ne'])
    (by simpa [hy.ne', add_comm] using h)

private def pairs : Fin 4 → Signed 2
  | 0 => twoForm 2 3 1 1 (by decide) (by decide) (by decide) (by decide)
      (by simpa [gregory] using Real.arctan_inv_2_add_arctan_inv_3)
  | 1 => twoForm 2 7 2 (-1) (by decide) (by decide) (by decide) (by decide)
      (by simpa [gregory, sub_eq_add_neg] using Real.two_mul_arctan_inv_2_sub_arctan_inv_7)
  | 2 => twoForm 3 7 2 1 (by decide) (by decide) (by decide) (by decide)
      (by simpa [gregory] using Real.two_mul_arctan_inv_3_add_arctan_inv_7)
  | 3 => twoForm 5 239 4 (-1) (by decide) (by decide) (by decide) (by decide)
      (by simpa [gregory, sub_eq_add_neg] using Real.four_mul_arctan_inv_5_sub_arctan_inv_239)

private lemma signed_two : 4 ≤ #(Signed 2) := by
  have hf : Function.Injective pairs := by
    intro i j h
    have he := congrArg (fun s : Signed 2 => s.val.1) h
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd he (by decide)
  simpa using Cardinal.mk_le_of_injective hf


private lemma expand (k x : ℕ) (hx : 0 < x) :
    ∃ l : List ℕ, l.length = k+1 ∧ l.Pairwise (· > ·) ∧
      (∀ d ∈ l, x ≤ d) ∧ (l.map gregory).sum = gregory x := by
  induction k generalizing x with
  | zero => exact ⟨[x], by simp⟩
  | succ k ih =>
    have h : x+1 < stepDen x := by unfold stepDen; nlinarith
    obtain ⟨l,hl,ho,hp,ht⟩ := ih (stepDen x) (by omega)
    refine ⟨l ++ [x+1], by simp [hl], ?_, ?_, ?_⟩
    · rw [List.pairwise_append]
      exact ⟨ho, by simp, fun d hd y hy => by
        rw [show y = x+1 by simpa using hy]; exact lt_of_lt_of_le h (hp d hd)⟩
    · intro d hd
      rcases List.mem_append.mp hd with hd | hd
      · exact le_trans (by omega : x ≤ stepDen x) (hp d hd)
      · simp at hd
        omega
    · simp [ht, split_one hx, add_comm]

/- The displayed problem permits dependencies. Combine Euler's and
   Hermann's formulas with weights -(k+1) and k+2 and expand G(7).
   Even after collecting terms the coefficient at 2 recovers k. -/
private lemma signed_infinite (n : ℕ) (hn : 3 ≤ n) : #(Signed n) = ℵ₀ := by
  obtain ⟨l,hl,ho,hp,ht⟩ := expand (n-3) 7 (by decide)
  let c (k d : ℕ) : ℤ := if d = 2 then k+3 else if d = 3 then -(k:ℤ)-1 else -(k:ℤ)-2
  have hlen : (l ++ [3,2]).length = n := by simp; omega
  have hord : (l ++ [3,2]).Pairwise (· > ·) := by
    rw [List.pairwise_append]
    refine ⟨ho, by decide, ?_⟩
    intro d hd y hy
    have := hp d hd
    simp at hy
    omega
  have hpos (d : ℕ) (hd : d ∈ l ++ [3,2]) : 0 < d := by
    rcases List.mem_append.mp hd with hl' | hl'
    · have := hp d hl'
      omega
    · simp at hl'
      omega
  have hc (k d : ℕ) (_ : d ∈ l ++ [3,2]) : c k d ≠ 0 := by
    unfold c
    split_ifs <;> omega
  have he : gregory 2 + gregory 3 = π/4 := by
    simpa [gregory] using Real.arctan_inv_2_add_arctan_inv_3
  have hh : 2 * gregory 2 - gregory 7 = π/4 := by
    simpa [gregory] using Real.two_mul_arctan_inv_2_sub_arctan_inv_7
  have total (k : ℕ) :
      ((l ++ [3,2]).map fun d => (c k d : ℝ) * gregory d).sum = π/4 := by
    have tailEq : (l.map fun d => (c k d : ℝ) * gregory d).sum =
        (-(k:ℝ)-2) * (l.map gregory).sum := by
      rw [← List.sum_map_mul_left]
      apply congrArg List.sum
      apply List.map_inj_left.mpr
      intro d hd
      have := hp d hd
      simp [c, show d ≠ 2 by omega, show d ≠ 3 by omega]
    rw [List.map_append, List.sum_append, tailEq, ht]
    simp [c]
    linear_combination (-(k:ℝ)-1) * he + ((k:ℝ)+2) * hh
  let F : ℕ → Signed n := fun k => pack _ (c k) hlen hord hpos (hc k) (total k)
  apply le_antisymm (signed_le n)
  rw [← Cardinal.mk_nat]
  apply Cardinal.mk_le_of_injective (f := F)
  intro i j hij
  have h := congrArg (fun s : Signed n => s.val.2 2) hij
  simpa [F,pack,c] using h

end
end OMA.S_mo_469808_c2

open OMA.S_mo_469808_c2

theorem OMA.solution : type_of% @OMA.S_mo_469808_c2.main := by
  refine ⟨?_, signed_one, signed_two, signed_infinite⟩
  intro n hn
  refine ⟨many n hn, ?_, ?_, signed_le n, ?_, unit_upper n⟩
  · apply Cardinal.mk_le_of_injective (f := asSigned (n := n))
    intro s t h
    exact Subtype.ext (Subtype.ext (congrArg (fun u : Nondegenerate n => u.val.val.1) h))
  · exact Cardinal.mk_le_of_injective (f := fun s : Nondegenerate n => s.val)
      Subtype.val_injective
  · exact Cardinal.mk_le_of_injective (f := fun s : IndependentUnits n => s.val)
      Subtype.val_injective
