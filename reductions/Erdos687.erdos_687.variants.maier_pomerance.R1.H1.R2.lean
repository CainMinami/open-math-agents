import OMAReductions.R_Erdos687_erdos_687_variants_maier_pomerance_R1

-- Reduction Erdos687.erdos_687.variants.maier_pomerance.R1.H1.R2 of step Erdos687.erdos_687.variants.maier_pomerance.R1.H1
-- Credit: @para1lel

/-!
A two-stage sieve for the Maier–Pomerance bound.

To get the endpoint log² times a fixed log-log loss, it suffices to have
a uniform lower sieve after shaving off any fixed positive logarithmic
power from the prime cutoff. H1 is the open part. H2 concerns a single
short interval of indices. H3 concerns only reciprocals of primes.

If the whole interval is covered, every survivor in S must be hit by
some prime p in (z,x]. On a single progression n = b mod p, division
by p is injective and sends S to a set still missing a residue mod
every prime up to z. Apply H2 at min(z,1+floor(y/p)), which is at least
log x, and sum. H3 makes the resulting total at most half the mass
required by H1. No disjointness among the progressions is assumed.
-/
namespace OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R1_H1_R2
open Asymptotics Filter Finset Erdos687
open scoped Topology

/-- Open lower sieve problem. Stop short of x by any fixed positive
power of log x. The constants in the lower bound are uniform in δ,
although the starting point may depend on δ. -/
def H1 : Prop :=
  ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ δ : ℝ, 0 < δ → ∀ᶠ x : ℕ in atTop,
    ∀ z y : ℕ, z * Real.log x ^ δ ≤ (x:ℝ) →
    (x:ℝ) * Real.log x ^ (2:ℝ) * Real.log (Real.log x) ^ C < y →
    ∀ a : ℕ → ℕ, ∃ S : Finset ℕ, S ⊆ Icc 1 y ∧
      (∀ n ∈ S, ∀ q ≤ z, q.Prime → ¬ n ≡ a q [MOD q]) ∧
      c * y ≤ (S.card:ℝ) * Real.log x

/-- One-dimensional upper sieve. A short set of indices omitting a
residue at every prime up to t has density O(1/log t) when t ≤ m. -/
def H2 : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ m t : ℕ, 2 ≤ t → t ≤ m → ∀ T : Finset ℕ,
    T ⊆ range m → (∀ q ≤ t, q.Prime → ∃ r : ℕ, ∀ n ∈ T, ¬ n ≡ r [MOD q]) →
    (T.card:ℝ) * Real.log t ≤ K * m

/-- A short prime range with small harmonic mass. The logarithmic
saving δ may depend on the requested budget η. -/
def H3 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ x : ℕ in atTop, ∃ z : ℕ,
    Real.log x ≤ z ∧ z * Real.log x ^ δ ≤ (x:ℝ) ∧
    (∑ p ∈ (Ioc z x).filter Nat.Prime, (p:ℝ)⁻¹) * Real.log x ≤
      η * Real.log (Real.log x)

theorem compressed_omits {q p b a : ℕ} (hq : q.Prime) (hp : p.Prime) (lt : q < p) :
    ∃ r : ℕ, ∀ n : ℕ, n ≡ b [MOD p] → ¬ n ≡ a [MOD q] → ¬ n / p ≡ r [MOD q] := by
  have : Fact q.Prime := ⟨hq⟩
  have up : (p : ZMod q) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => lt.ne ((Nat.prime_dvd_prime_iff_eq hq hp).mp h)
  let z : ZMod q := (a - ((b%p:ℕ):ZMod q)) / p
  refine ⟨z.val, ?_⟩
  intro n hb ha hr
  apply ha
  have hr' := (ZMod.natCast_eq_natCast_iff _ _ q).mpr hr
  rw [ZMod.natCast_zmod_val] at hr'
  have eq : b%p + p*(n/p) = n := by
    rw [← show n%p = b%p from hb, Nat.mod_add_div]
  apply (ZMod.natCast_eq_natCast_iff _ _ q).mp
  calc
    _ = ((b%p:ℕ):ZMod q) + p * ((n/p:ℕ):ZMod q) := by rw [← Nat.cast_mul, ← Nat.cast_add, eq]
    _ = _ := by rw [hr'];unfold z;rw [mul_div_cancel₀ _ up];ring

theorem compressed {S : Finset ℕ} {a : ℕ → ℕ} {y z p : ℕ}
    (hs : S ⊆ Icc 1 y) (avoid : ∀ n ∈ S, ∀ q ≤ z, q.Prime → ¬ n ≡ a q [MOD q])
    (hp : p.Prime) (hz : z < p) :
    let B := S.filter fun n => n ≡ a p [MOD p]
    let T := B.image (· / p)
    T.card = B.card ∧ T ⊆ range (y/p+1) ∧
      ∀ q ≤ z, q.Prime → ∃ r : ℕ, ∀ n ∈ T, ¬ n ≡ r [MOD q] := by
  intro B T
  refine ⟨card_image_iff.mpr ?_,?_,?_⟩
  · intro u hu v hv eq
    have e : u%p = v%p := (mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm
    change u/p = v/p at eq
    have l := Nat.mod_add_div u p
    rw [eq,e,Nat.mod_add_div] at l
    exact l.symm
  · intro v hv
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
    exact mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (mem_Icc.mp (hs (mem_filter.mp hu).1)).2))
  · intro q hq hpr
    obtain ⟨r,hr⟩ := compressed_omits (a := a q) (b := a p) hpr hp (hq.trans_lt hz)
    refine ⟨r,fun v hv => ?_⟩
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
    obtain ⟨hsu,e⟩ := mem_filter.mp hu
    exact hr u e (avoid _ hsu q hq hpr)

private theorem capacity {K : ℝ} (pos : 0 < K)
    (sieve : ∀ m t : ℕ, 2 ≤ t → t ≤ m → ∀ T : Finset ℕ,
      T ⊆ range m → (∀ q ≤ t, q.Prime → ∃ r : ℕ, ∀ n ∈ T, ¬ n ≡ r [MOD q]) →
      (T.card:ℝ) * Real.log t ≤ K * m)
    {x y z : ℕ} (hx : 2 ≤ Real.log x) (hz : Real.log x ≤ z)
    (hy : (x:ℝ)*Real.log x ≤ y)
    {S : Finset ℕ} {a : ℕ → ℕ} (hs : S ⊆ Icc 1 y)
    (avoid : ∀ n ∈ S, ∀ q ≤ z, q.Prime → ¬ n ≡ a q [MOD q])
    (p : ℕ) (hp : p ∈ (Ioc z x).filter Nat.Prime) :
    ((S.filter fun n => n ≡ a p [MOD p]).card:ℝ) * Real.log (Real.log x)
      ≤ 2 * K * y * (p:ℝ)⁻¹ := by
  obtain ⟨hi,pr⟩ := mem_filter.mp hp
  obtain ⟨lt,le⟩ := mem_Ioc.mp hi
  obtain ⟨eq,sub,miss⟩ := compressed hs avoid pr lt
  let m := y/p+1
  let t := min z m
  have pp : (0:ℝ)<p := by exact_mod_cast pr.pos
  have l : Real.log x ≤ (y:ℝ)/p := by
    rw [le_div_iff₀ pp,mul_comm]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast le : (p:ℝ) ≤ x) (by linarith)).trans hy
  have lm : Real.log x ≤ (m:ℝ) := by
    apply le_trans l
    rw [div_le_iff₀ pp]
    have : y < m*p := by
      unfold m
      rw [add_mul,one_mul,mul_comm (y/p)]
      have := Nat.mod_lt y pr.pos
      have := Nat.mod_add_div y p
      omega
    exact_mod_cast this.le
  have um : (m:ℝ) ≤ 2*((y:ℝ)/p) := by
    have u : (↑(y/p:ℕ):ℝ) ≤ (y:ℝ)/p := Nat.cast_div_le
    unfold m
    rw [Nat.cast_add,Nat.cast_one]
    linarith
  have tl : Real.log x ≤ (t:ℝ) := by rw [show t = min z m from rfl,Nat.cast_min];exact le_min hz lm
  have ht : 2 ≤ t := by exact_mod_cast hx.trans tl
  rw [← eq]
  calc
    _ ≤ _ * Real.log t := mul_le_mul_of_nonneg_left
      (Real.log_le_log (by linarith) tl) (Nat.cast_nonneg _)
    _ ≤ K * m := sieve m t ht (min_le_right _ _) _ sub
      (fun q hq => miss q (hq.trans (min_le_left _ _)))
    _ ≤ K * (2*((y:ℝ)/p)) := mul_le_mul_of_nonneg_left um pos.le
    _ = _ := by ring

private theorem tooMany {x y z : ℕ} (hx : 2 ≤ Real.log x)
    {K c : ℝ} (pK : 0 < K) (pc : 0 < c) (py : (0:ℝ) < y)
    (budget : (∑ p ∈ (Ioc z x).filter Nat.Prime, (p:ℝ)⁻¹) * Real.log x ≤
        c/(4*K) * Real.log (Real.log x))
    {a : ℕ → ℕ} (cov : ∀ n ∈ Icc 1 y, ∃ p ≤ x, p.Prime ∧ n ≡ a p [MOD p])
    {S : Finset ℕ} (hs : S ⊆ Icc 1 y)
    (avoid : ∀ n ∈ S, ∀ q ≤ z, q.Prime → ¬ n ≡ a q [MOD q])
    (mass : c*y ≤ (S.card:ℝ)*Real.log x)
    (cap : ∀ p ∈ (Ioc z x).filter Nat.Prime,
      ((S.filter fun n => n ≡ a p [MOD p]).card:ℝ) * Real.log (Real.log x)
        ≤ 2*K*y*(p:ℝ)⁻¹) : False := by
  let P := (Ioc z x).filter Nat.Prime
  let B := fun p => S.filter (fun n => n ≡ a p [MOD p])
  have sub : S ⊆ P.biUnion B := by
    intro n hn
    obtain ⟨p,le,pr,hit⟩ := cov n (hs hn)
    have lt : z < p := lt_of_not_ge (fun h => avoid n hn p h pr hit)
    exact mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨mem_Ioc.mpr ⟨lt,le⟩,pr⟩,mem_filter.mpr ⟨hn,hit⟩⟩
  have count : (S.card:ℝ) ≤ ∑ p ∈ P, ((B p).card:ℝ) := by
    exact_mod_cast ((card_le_card sub).trans (card_biUnion_le : (P.biUnion B).card ≤ _))
  have l : 0 < Real.log x := by linarith
  have ll := Real.log_pos (show 1 < Real.log x by linarith)
  have cost : (S.card:ℝ)*Real.log (Real.log x) ≤
      2*K*y*(∑ p ∈ P, (p:ℝ)⁻¹) := by
    apply le_trans (mul_le_mul_of_nonneg_right count ll.le)
    rw [sum_mul,mul_sum]
    exact sum_le_sum cap
  have bad : c*y*Real.log (Real.log x) ≤ c*y*Real.log (Real.log x)/2 := by
    calc
      _ ≤ (S.card:ℝ)*Real.log x *Real.log (Real.log x) :=
        mul_le_mul_of_nonneg_right mass ll.le
      _ = (S.card:ℝ)*Real.log (Real.log x)*Real.log x := by ring
      _ ≤ 2*K*y*(∑ p ∈ P,(p:ℝ)⁻¹)*Real.log x := mul_le_mul_of_nonneg_right cost l.le
      _ = 2*K*y*((∑ p ∈ P,(p:ℝ)⁻¹)*Real.log x) := by ring
      _ ≤ 2*K*y*(c/(4*K) * Real.log (Real.log x)) :=
        mul_le_mul_of_nonneg_left budget (by positivity)
      _ = _ := by field_simp;ring
  linarith [show 0 < c*y*Real.log (Real.log x) by positivity]

theorem main : H1 → H2 → H3 → OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R1.H1 := by
  rintro ⟨C,c,pC,pc,lower⟩ ⟨K,pK,sieve⟩ cutoff
  obtain ⟨δ,pδ,rangeBound⟩ := cutoff (c/(4*K)) (by positivity)
  refine ⟨C,pC,Asymptotics.isBigO_iff.mpr ⟨1,?_⟩⟩
  have tl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [rangeBound,lower δ pδ,tl.eventually (eventually_ge_atTop 2),
    (Real.tendsto_log_atTop.comp tl).eventually (eventually_ge_atTop 1)]
    with x edge small hx hh
  obtain ⟨z,hz,cut,budget⟩ := edge
  let M := (x:ℝ)*Real.log x ^ (2:ℝ)*Real.log (Real.log x)^C
  change 2 ≤ Real.log x at hx
  change 1 ≤ Real.log (Real.log x) at hh
  have l : 0 < Real.log x := by linarith
  have short : (x:ℝ)*Real.log x ≤ M := by
    have sq : Real.log x ≤ Real.log x ^ (2:ℝ) := by
      rw [Real.rpow_two]
      nlinarith
    exact (mul_le_mul_of_nonneg_left sq (Nat.cast_nonneg x)).trans
      (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hh pC))
  have nonneg := (show 0 ≤ (x:ℝ)*Real.log x by positivity).trans short
  have ub : Y x ≤ ⌊M⌋₊ := by
    apply csSup_le
    · refine ⟨0,fun _ => 0,?_⟩
      simp
    intro y hy
    apply Nat.le_floor
    by_contra! wide
    obtain ⟨a,cov⟩ := hy
    obtain ⟨S,hs,avoid,mass⟩ := small z y cut wide a
    exact tooMany hx pK pc (nonneg.trans_lt wide) budget cov hs avoid mass
      (capacity pK sieve hx hz (short.trans wide.le) hs avoid)
  have ub' : (Y x:ℝ) ≤ M := (Nat.cast_le.mpr ub).trans (Nat.floor_le nonneg)
  change ‖(Y x:ℝ)‖ ≤ 1 * ‖M‖
  rwa [one_mul,Real.norm_of_nonneg nonneg,Real.norm_of_nonneg (Nat.cast_nonneg _)]
end OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R1_H1_R2
