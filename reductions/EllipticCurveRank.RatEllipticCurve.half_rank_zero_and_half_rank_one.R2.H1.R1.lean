import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_half_rank_zero_and_half_rank_one_R2

/-!
-- Credit: @djinyus
-- Source: https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/EllipticCurveRank.lean

Twist pairing and interpolation for the rank parity question. The cutoffs 108 m^6
correspond to integral rectangles with half-widths 3 m^2 and 2 m^3.
-/

namespace OMA.R_EllipticCurveRank_RatEllipticCurve_half_rank_zero_and_half_rank_one_R2_H1_R1

open EllipticCurveRank EllipticCurveRank.RatEllipticCurve Filter
open scoped Topology Classical

private lemma coords {E F : RatEllipticCurve} (ha : E.A = F.A) (hb : E.B = F.B) : E = F := by
  cases E
  cases F
  simp_all

private lemma twist_exists : ∃ T : RatEllipticCurve → RatEllipticCurve,
    ∀ E, (T E).A = E.A ∧ (T E).B = -E.B := by
  refine ⟨fun E => ⟨E.A, -E.B, ?_, ?_⟩, fun _ => ⟨rfl, rfl⟩⟩
  · intro p hp h
    exact E.reduced p hp ⟨h.1, dvd_neg.mp h.2⟩
  · rw [neg_sq]
    exact E.Δ_ne_zero

private lemma in_rect (E : RatEllipticCurve) (m : ℕ) :
    E ∈ heightLE (108*m^6) ↔ E.A.natAbs ≤ 3*m^2 ∧ E.B.natAbs ≤ 2*m^3 := by
  change max (4*E.A.natAbs^3) (27*E.B.natAbs^2) ≤ _ ↔ _
  rw [max_le_iff, ← Nat.pow_le_pow_iff_left (a := E.A.natAbs) (n := 3) (by decide),
    ← Nat.pow_le_pow_iff_left (a := E.B.natAbs) (n := 2) (by decide)]
  rw [show (3*m^2)^3 = 27*m^6 by ring, show (2*m^3)^2 = 4*m^6 by ring]
  omega

private lemma icard (n : ℕ) : (Finset.Icc (-(n : ℤ)) n).card = 2*n+1 := by
  rw [Int.card_Icc]
  omega

private lemma sandwich (N H : ℕ) (h : 108*N^6 ≤ H) :
    ∃ m ≥ N, 108*m^6 ≤ H ∧ H < 108*(m+1)^6 := by
  let P := fun i : ℕ => 108*i^6 ≤ H
  let m := Nat.findGreatest P H
  have hn : N ≤ H := by have := Nat.le_self_pow (by decide : 6 ≠ 0) N; omega
  refine ⟨m, Nat.le_findGreatest hn (show P N from h),
    Nat.findGreatest_spec hn (show P N from h), ?_⟩
  by_contra! h'
  have hu : m+1 ≤ H := by have := Nat.le_self_pow (by decide : 6 ≠ 0) (m+1); omega
  exact Nat.findGreatest_is_greatest (P := P) (show m < m+1 by omega) hu h'

/-- Count both the fixed points and the part between consecutive boxes by injecting
into the difference of two integer rectangles. This overcounts singular models. -/
private lemma boundary (m H : ℕ) (hm : 1 ≤ m)
    (hi : H < 108*(m+1)^6) :
    (heightLE H).Finite ∧
    (heightLE H \ {E ∈ heightLE (108*m^6) | E.B ≠ 0}).ncard ≤ 1000*m^4 := by
  let I := fun n : ℕ => Finset.Icc (-(n : ℤ)) n
  let U := I (3*(m+1)^2) ×ˢ I (2*(m+1)^3)
  let L := I (3*m^2) ×ˢ (I (2*m^3)).erase 0
  let f := fun E : RatEllipticCurve => (E.A, E.B)
  have hf : Function.Injective f := fun _ _ e => coords (congrArg Prod.fst e) (congrArg Prod.snd e)
  have hu : Set.MapsTo f (heightLE H) (U : Set (ℤ × ℤ)) := by
    intro E hE
    obtain ⟨ha,hb⟩ := (in_rect E (m+1)).mp (le_trans (show E.naiveHeight ≤ H from hE) hi.le)
    simp only [U, I, f, Finset.mem_coe, Finset.mem_product, Finset.mem_Icc]
    omega
  have sub : L ⊆ U := by
    have ha : 3*m^2 ≤ 3*(m+1)^2 := by gcongr; omega
    have hb : 2*m^3 ≤ 2*(m+1)^3 := by gcongr; omega
    intro p hp
    simp only [L, U, I, Finset.mem_product, Finset.mem_erase, Finset.mem_Icc] at hp ⊢
    omega
  refine ⟨Set.Finite.of_injOn hu hf.injOn U.finite_toSet, ?_⟩
  apply le_trans (Set.ncard_le_ncard_of_injOn (t := (↑(U \ L) : Set (ℤ × ℤ)))
    f ?_ hf.injOn (U \ L).finite_toSet)
  · rw [Set.ncard_coe_finset, Finset.card_sdiff_of_subset sub]
    have hz : (0 : ℤ) ∈ I (2*m^3) := by simp [I]
    simp only [U, L, Finset.card_product, Finset.card_erase_of_mem hz, I, icard,
      Nat.add_sub_cancel]
    apply Nat.sub_le_iff_le_add.mpr
    have h2 := Nat.pow_le_pow_right hm (by decide : 2 ≤ 4)
    have h3 := Nat.pow_le_pow_right hm (by decide : 3 ≤ 4)
    have h1 := Nat.pow_le_pow_right hm (by decide : 1 ≤ 4)
    rw [pow_one] at h1
    linarith
  · intro E hE
    refine Finset.mem_sdiff.mpr ⟨hu hE.1, fun hL => hE.2 ?_⟩
    simp only [L, I, f, Finset.mem_product, Finset.mem_erase, Finset.mem_Icc] at hL
    exact ⟨(in_rect E m).mpr (by omega), hL.2.1⟩

private lemma split_card {α : Type} {S : Set α} (hs : S.Finite) (P Q : α → Prop)
    (h : ∀ x ∈ S, P x ↔ ¬ Q x) :
    S.ncard = {x ∈ S | P x}.ncard + {x ∈ S | Q x}.ncard := by
  have he : S = {x ∈ S | P x} ∪ {x ∈ S | Q x} := by
    ext x
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    by_cases hx : x ∈ S
    · simp [hx, h x hx, or_comm, Classical.em]
    · simp [hx]
  exact (congrArg Set.ncard he).trans (Set.ncard_union_eq
    (Set.disjoint_left.mpr fun x hx hy => (h x hx.1).mp hx.2 hy.2)
    (hs.subset fun _ hx => hx.1) (hs.subset fun _ hx => hx.1))

/-- The two off-diagonal terms occur with the same multiplicity in the even and odd
counts. The common contribution is independent of the requested parity. -/
private lemma pair_count (T : RatEllipticCurve → RatEllipticCurve)
    (hT : ∀ E, (T E).A = E.A ∧ (T E).B = -E.B)
    (h : ℕ) (hs : (heightLE h).Finite) :
    ∃ d : ℕ, ∀ r : ℕ, r < 2 →
      {E ∈ heightLE h | E.B ≠ 0 ∧ E.rank % 2 = r}.ncard =
      2 * {E ∈ heightLE h | 0 < E.B ∧ E.rank % 2 = r ∧ (T E).rank % 2 = r}.ncard + d := by
  let D := fun i j : ℕ =>
    {E ∈ heightLE h | 0 < E.B ∧ E.rank % 2 = i ∧ (T E).rank % 2 = j}
  have invol : Function.Involutive T := fun E => coords
    ((hT _).1.trans (hT E).1) (by rw [(hT _).2, (hT E).2, neg_neg])
  have same (E : RatEllipticCurve) : T E ∈ heightLE h ↔ E ∈ heightLE h := by
    simp only [heightLE, Set.mem_ofPred_eq, naiveHeight, (hT E).1, (hT E).2, Int.natAbs_neg]
  refine ⟨(D 0 1).ncard + (D 1 0).ncard, fun r hr => ?_⟩
  let R := {E ∈ heightLE h | E.B ≠ 0 ∧ E.rank % 2 = r}
  let P := {E ∈ heightLE h | 0 < E.B ∧ E.rank % 2 = r}
  let N := {E ∈ heightLE h | E.B < 0 ∧ E.rank % 2 = r}
  let Q := {E ∈ heightLE h | 0 < E.B ∧ (T E).rank % 2 = r}
  have he : R.ncard = P.ncard + N.ncard := by
    have e := split_card (S := R) (hs.subset fun _ he => he.1)
      (fun E => 0 < E.B) (fun E => E.B < 0) (by intro E hE; have := hE.2.1; omega)
    rw [e]
    congr 2 <;> ext x <;> simp only [R, P, N, Set.mem_ofPred_eq] <;> grind
  have hn : N.ncard = Q.ncard := by
    apply Set.ncard_congr (fun E _ => T E)
    · intro E he
      exact ⟨(same E).mpr he.1, by rw [(hT E).2]; exact neg_pos.mpr he.2.1,
        by rw [invol E]; exact he.2.2⟩
    · exact fun _ _ _ _ e => invol.injective e
    · intro E he
      exact ⟨T E, ⟨(same E).mpr he.1, by rw [(hT E).2]; exact neg_neg_of_pos he.2.1,
        he.2.2⟩, invol E⟩
  have hp : P.ncard = (D r 0).ncard + (D r 1).ncard := by
    have e := split_card (S := P) (hs.subset fun _ he => he.1)
      (fun E => (T E).rank % 2 = 0) (fun E => (T E).rank % 2 = 1) (by intros; omega)
    rw [e]
    congr 2 <;> ext x <;> simp only [P, D, Set.mem_ofPred_eq] <;> tauto
  have hq : Q.ncard = (D 0 r).ncard + (D 1 r).ncard := by
    have e := split_card (S := Q) (hs.subset fun _ he => he.1)
      (fun E => E.rank % 2 = 0) (fun E => E.rank % 2 = 1) (by intros; omega)
    rw [e]
    congr 2 <;> ext x <;> simp only [Q, D, Set.mem_ofPred_eq] <;> tauto
  change R.ncard = 2 * (D r r).ncard + _
  rw [he, hn, hp, hq]
  interval_cases r <;> ring

private lemma transfer {a b x y d N m t C k : ℕ} (hc : 0 < C) (hk : k = 3*C*t)
    (hm : 1000*k ≤ m) (lower : m^5 ≤ C*N)
    (ha : a ≤ 2*x + d + 1000*m^4) (hb : 2*y + d ≤ b)
    (he : k*x ≤ k*y + m^5) :
    t*a ≤ t*b + N := by
  have he' : k * (1000*m^4) ≤ m^5 := by
    calc
      _ = 1000*k * m^4 := by ring
      _ ≤ m * m^4 := Nat.mul_le_mul_right _ hm
      _ = _ := by ring
  have h : k*a ≤ k*b + 3*m^5 := by
    calc
      _ ≤ k * (2*x + d + 1000*m^4) := Nat.mul_le_mul_left _ ha
      _ = 2*(k*x) + k*d + k*(1000*m^4) := by ring
      _ ≤ 2*(k*y + m^5) + k*d + m^5 := by omega
      _ = k * (2*y+d) + 3*m^5 := by ring
      _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_left _ hb) _
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 3*C by omega)
  calc
    _ = k*a := by rw [hk]; ring
    _ ≤ k*b + 3*(C*N) := h.trans (by omega)
    _ = _ := by rw [hk]; ring

private lemma half_bound {a b N t : ℕ} (ht : 0 < t) (hn : 0 < N)
    (hs : N = a+b) (ha : t*a ≤ t*b + N) (hb : t*b ≤ t*a + N) :
    dist ((a : ℝ) / N) (1 / 2) ≤ 1 / (t : ℝ) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast hn
  have hT : (0 : ℝ) < t := by exact_mod_cast ht
  have fab : (t : ℝ)*a ≤ t*b + N := by exact_mod_cast ha
  have fba : (t : ℝ)*b ≤ t*a + N := by exact_mod_cast hb
  have eq : (N : ℝ) = a + (b : ℝ) := by exact_mod_cast hs
  rw [Real.dist_eq, abs_le]
  constructor <;> field_simp <;> nlinarith [congrArg (fun z : ℝ => (t : ℝ)*z) eq]

/-- Only count pairs with the same parity. Count each pair once, at positive B.
The imbalance of even-even and odd-odd pairs is required to be o(m^5). -/
def H1 : Prop :=
  ∀ T : RatEllipticCurve → RatEllipticCurve,
    (∀ E, (T E).A = E.A ∧ (T E).B = -E.B) →
    ∀ k : ℕ, ∀ᶠ m : ℕ in atTop,
      let c := fun r : ℕ =>
        {E ∈ heightLE (108*m^6) | 0 < E.B ∧ E.rank % 2 = r ∧ (T E).rank % 2 = r}.ncard
      k * c 0 ≤ k * c 1 + m^5 ∧ k * c 1 ≤ k * c 0 + m^5

/-- A lower bound on the number of reduced nonsingular models in the boxes.
No information about ranks or the leading asymptotic constant is needed. -/
def H2 : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∀ᶠ m : ℕ in atTop, m^5 ≤ C * (heightLE (108*m^6)).ncard

theorem main : H1 → H2 →
    OMA.R_EllipticCurveRank_RatEllipticCurve_half_rank_zero_and_half_rank_one_R2.H1 := by
  intro hpair hc r hr
  obtain ⟨T, hT⟩ := twist_exists
  obtain ⟨C, hC, hc⟩ := hc
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨u, hu⟩ := exists_nat_one_div_lt hε
  let t := u+1
  let k := 3*C*t
  have ht : 0 < t := Nat.succ_pos _
  obtain ⟨M, hM⟩ := eventually_atTop.1 ((hpair T hT k).and hc)
  filter_upwards [eventually_ge_atTop (108*(M+1000*k+1)^6)] with H hH
  obtain ⟨m, hm, lo, hi⟩ := sandwich _ _ hH
  obtain ⟨fin, err⟩ := boundary m H (by omega) hi
  have sub : heightLE (108*m^6) ⊆ heightLE H :=
    fun E he => le_trans (show E.naiveHeight ≤ 108*m^6 from he) lo
  obtain ⟨d, hd⟩ := pair_count T hT _ (fin.subset sub)
  let N := (heightLE H).ncard
  let f := fun i : ℕ => {E ∈ heightLE H | E.rank % 2 = i}.ncard
  let c := fun i : ℕ =>
    {E ∈ heightLE (108*m^6) | 0 < E.B ∧ E.rank % 2 = i ∧ (T E).rank % 2 = i}.ncard
  have bound (i : ℕ) (hi' : i < 2) :
      2*c i + d ≤ f i ∧ f i ≤ 2*c i + d + 1000*m^4 := by
    let A := {E ∈ heightLE (108*m^6) | E.B ≠ 0 ∧ E.rank % 2 = i}
    let P := {E ∈ heightLE H | E.rank % 2 = i}
    have hp : P.Finite := fin.subset fun _ he => he.1
    have sap : A ⊆ P := fun E he => ⟨sub he.1, he.2.2⟩
    have sex : P \ A ⊆ heightLE H \ {E ∈ heightLE (108*m^6) | E.B ≠ 0} :=
      fun E he => ⟨he.1.1, fun h => he.2 ⟨h.1, h.2, he.1.2⟩⟩
    have ed := (Set.ncard_le_ncard sex (fin.subset Set.sdiff_subset)).trans err
    have add := Set.ncard_sdiff_add_ncard_of_subset sap hp
    have eq : A.ncard = 2*c i + d := hd i hi'
    change 2*c i + d ≤ P.ncard ∧ P.ncard ≤ 2*c i + d + 1000*m^4
    omega
  obtain ⟨he, hlow⟩ := hM m (by omega)
  have lower : m^5 ≤ C*N := hlow.trans (Nat.mul_le_mul_left _ (Set.ncard_le_ncard sub fin))
  have hn : 0 < N := Nat.pos_of_ne_zero fun z => by
    rw [z, mul_zero] at lower
    have hm' : 0 < m := by omega
    exact (not_lt_of_ge lower) (by positivity)
  have hsum : N = f 0 + f 1 := split_card fin (fun E => E.rank % 2 = 0)
    (fun E => E.rank % 2 = 1) (by intros; omega)
  have h01 : t * f 0 ≤ t * f 1 + N :=
    transfer hC (rfl : k = 3*C*t) (by omega) lower (bound 0 (by decide)).2
      (bound 1 (by decide)).1 he.1
  have h10 : t * f 1 ≤ t * f 0 + N :=
    transfer hC (rfl : k = 3*C*t) (by omega) lower (bound 1 (by decide)).2
      (bound 0 (by decide)).1 he.2
  have hu' : 1 / (t : ℝ) < ε := by simpa [t] using hu
  change dist ((f r : ℝ) / N) (1 / 2) < ε
  interval_cases r
  · exact lt_of_le_of_lt (half_bound ht hn hsum h01 h10) hu'
  · exact lt_of_le_of_lt (half_bound ht hn (hsum.trans (Nat.add_comm _ _)) h10 h01) hu'

end OMA.R_EllipticCurveRank_RatEllipticCurve_half_rank_zero_and_half_rank_one_R2_H1_R1
