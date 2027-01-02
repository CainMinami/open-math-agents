import OMAReductions.R_arxiv_2607_23004_R1_H4_R1_H2_R1

-- Credit: @Qwert-ly

/-!
# The signed incidence bound on thirteen points

The four steps certify the diagonal, extract equality in the signed
form, eliminate the long progressions and invert the five-term remainder.
Only the first two steps use weights. The last two work with upper sums
on a fixed list of progressions, independently of the coordinate map.
-/

namespace OMA.R_arxiv_2607_23004_R1_H4_R1_H2_R1_H1_R1
open OMA.S_arxiv_2607_23004
open scoped Classical

/-- Point one occupies the low bit. -/
private def enc (S : Finset ℕ) : ℕ := Finset.equivBitIndices.symm S / 2

private theorem enc_bit (S : Finset ℕ) (i : ℕ) :
    (enc S).testBit i = true ↔ i + 1 ∈ S := by
  let n := Finset.equivBitIndices.symm S
  have shift : (n / 2).testBit i = n.testBit (i + 1) := by
    have h := Nat.testBit_bit_succ i (n.testBit 0) (n >>> 1)
    rw [Nat.bit_testBit_zero_shiftRight_one] at h
    exact h.symm
  change (n / 2).testBit i = true ↔ _
  rw [shift, ← Nat.mem_bitIndices, ← List.mem_toFinset]
  change i + 1 ∈ Finset.equivBitIndices (Finset.equivBitIndices.symm S) ↔ _
  rw [Equiv.apply_symm_apply]

private theorem enc_inter (S T : Finset ℕ) : enc (S ∩ T) = enc S &&& enc T := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Bool.eq_iff_iff, Nat.testBit_land, Bool.and_eq_true_iff, enc_bit, enc_bit, enc_bit,
    Finset.mem_inter]

private theorem enc_lt {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 13) : enc S < 8192 := by
  have high (i : ℕ) (hi : 13 ≤ i) : (enc S).testBit i = false := by
    refine Bool.eq_false_iff.mpr (mt (enc_bit S i).mp ?_)
    intro h
    have hu := (Finset.mem_Icc.mp (hS h)).2
    omega
  apply Nat.lt_of_testBit (m := 8192) 13 (high 13 le_rfl) (by decide)
  intro j hj
  rw [high j hj.le]
  exact (Nat.testBit_eq_false_of_lt
    (show 8192 < 2 ^ j from lt_of_lt_of_le (by decide : 8192 < 2 ^ 14)
      (Nat.pow_le_pow_right (by decide) hj))).symm

private theorem enc_injOn {A : Finset (Finset ℕ)} (hA : IsArithInterFamily 13 A) :
    Set.InjOn enc (↑A : Set (Finset ℕ)) := by
  intro S hS T hT he
  apply Finset.ext
  intro x
  cases x with
  | zero =>
    have hs : 0 ∉ S := fun h =>
      (by decide : ¬ 1 ≤ (0 : ℕ)) (Finset.mem_Icc.mp (Finset.mem_powerset.mp (hA.1 hS) h)).1
    have ht : 0 ∉ T := fun h =>
      (by decide : ¬ 1 ≤ (0 : ℕ)) (Finset.mem_Icc.mp (Finset.mem_powerset.mp (hA.1 hT) h)).1
    exact iff_of_false hs ht
  | succ i =>
    rw [← enc_bit, ← enc_bit, he]

private abbrev Record := ℕ × ℕ × ℕ × ℕ × List ℕ

/-- The order and all five fields agree with the parent rank estimate. -/
private def R : List Record := [
  (127,73,85,126,[73,85,341,585,4681]),
  (254,146,170,252,[146,170,682,1170]),
  (508,292,340,504,[292,340,341,1364,2340]),
  (1016,584,680,1008,[584,585,680,682,2728,4680,4681]),
  (2032,1168,1360,2016,[1168,1170,1360,1364,1365,5456]),
  (2047,1057,1365,2047,[1057,1365]),
  (4064,2336,2720,4032,[2336,2340,2720,2728,2730]),
  (4094,2114,2730,4094,[2114,2730]),
  (5461,4161,4369,5460,[4161,4369,4681]),
  (8128,4672,5440,8064,[4672,4680,4681,5440,5456,5460,5461]),
  (8188,4228,5460,8188,[4228,5460,5461]),
  (511,0,0,510,[273,341,4369]),
  (1022,0,0,1020,[546,682]),
  (1023,0,0,1023,[585,4681]),
  (2044,0,0,2040,[1092,1364,1365]),
  (2046,0,0,2046,[1170]),
  (4088,0,0,4080,[2184,2728,2730]),
  (4092,0,0,4092,[2340]),
  (8176,0,0,8160,[4368,4369,5456,5460,5461]),
  (8184,0,0,8184,[4680,4681]),
  (8191,0,0,8191,[8191])]

private def W (V : Finset ℕ) (r : Record) : Prop :=
  r.2.1 ≠ 0 ∧ ∀ q ∈ [r.1,r.2.1,r.2.2.1], ∃ s ∈ V, r.1 &&& s = q

private def E (V : Finset ℕ) (r : Record) : Prop :=
  r.1 ∈ V ∧ r.2.2.2.1 ∈ V ∧ ∃ s ∈ r.2.2.2.2, s ∈ V

private noncomputable def active (V : Finset ℕ) : List Record :=
  R.filter fun r => decide (W V r ∨ E V r)

/-- The empty mask followed by the 78 pairs. -/
private def base : List ℕ :=
  0 :: (List.range 13).flatMap (fun j => (List.range j).map fun i => 2^j + 2^i)

/-- Each of these records accounts for one positive and two negative columns. -/
private def groups : List (ℕ × ℕ × ℕ) :=
  (R.filter fun r => r.2.1 != 0).map fun r => (r.1,r.2.1,r.2.2.1)

/-- Negative columns outside those eleven triples. -/
private def unpaired : List ℕ :=
  [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 7, 14, 21, 28, 42, 56, 84, 112,
    168, 224, 273, 336, 448, 546, 672, 896, 1092, 1344, 1792, 2184, 2688, 3584, 4368,
    5376, 7168, 15, 30, 60, 120, 240, 480, 585, 960, 1170, 1920, 2340, 3840, 4680, 7680,
    63, 126, 252, 504, 1008, 2016, 4032, 8064, 255, 510, 1020, 2040, 4080, 8160, 4095,
    8190]

private def five : List ℕ :=
  [31, 62, 124, 248, 341, 496, 682, 992, 1364, 1984, 2728, 3968, 4681, 5456, 7936]

/-- All progressions, including zero. The last block has lengths nine, ten and thirteen. -/
private def P : List ℕ :=
  base ++ unpaired ++ groups.flatMap (fun r => [r.1, r.2.1, r.2.2]) ++ five ++
    [511, 1022, 2044, 4088, 8176, 1023, 2046, 4092, 8184, 8191]

/-- Apply the signed weights to a table. Grouping the terms here permits the same
expansion over integers for the certificate and over rationals for the squares. -/
private def signedSum {G : Type} [AddCommGroup G] (g : ℕ → G) : G :=
  (base.map g).sum +
    (groups.map fun r => g r.1 - g r.2.1 - g r.2.2).sum - (unpaired.map g).sum

/-- Evaluate the same form on the submask indicator in a single pass. -/
private def D (s : ℕ) : ℤ := signedSum fun q => if q &&& s = q then (1 : ℤ) else 0

private def Enumerated : Prop :=
  ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 13 → IsAP S → enc S ∈ P ∧ enc S ≠ 0

private def MeetClosed : Prop := ∀ p ∈ P, ∀ q ∈ P, p &&& q ∈ P

private def Diagonal : Prop :=
  ∀ s : ℕ, s < 8192 → 0 ≤ D s ∧ (D s = 0 ↔ s ∈ P ∧ s ≠ 0)

private def Meets (V : Finset ℕ) : Prop :=
  ∀ s ∈ V, ∀ t ∈ V, s ≠ t → s &&& t ∈ P ∧ s &&& t ≠ 0

private def Nonstar (V : Finset ℕ) : Prop :=
  ∀ i : ℕ, ¬ ∀ s ∈ V, s.testBit i = true

/-- One incidence coordinate, linear in the row coefficients. -/
private noncomputable def z (V : Finset ℕ) (q : ℕ) : (V → ℚ) →ₗ[ℚ] ℚ :=
  ∑ s ∈ Finset.univ.filter (fun t : V => q &&& t.val = q),
    LinearMap.proj (R := ℚ) (φ := fun _ : V => ℚ) s

private theorem z_apply (V : Finset ℕ) (q : ℕ) (f : V → ℚ) :
    z V q f = ∑ s : V, if q &&& s.val = q then f s else 0 := by
  rw [z, LinearMap.sum_apply]
  exact Finset.sum_filter (s := Finset.univ) (fun s : V => q &&& s.val = q) f

private def values (V : Finset ℕ) (f : V → ℚ) (q : ℕ) : ℚ :=
  ∑ s : V, if q &&& s.val = q then f s else 0

/-- What equality in the signed form forces on the negative columns. -/
private def NegativeZeros (v : ℕ → ℚ) : Prop :=
  (∀ q ∈ unpaired, v q = 0) ∧
  ∀ r ∈ groups, (v r.2.1 = 0 ∨ v r.2.2 = 0) ∧
    (v r.1 = 0 → v r.2.1 = 0 ∧ v r.2.2 = 0)

/-- Diagonalize the signed form and use the mixed traces to control each triple. -/
private def SignedStep : Prop :=
  MeetClosed → Diagonal →
  ∀ V : Finset ℕ, (∀ s ∈ V, s < 8192) → Meets V →
  ∀ f : V → ℚ, (∀ q ∈ base, values V f q = 0) →
    (∀ r ∈ groups, (r.2.1 ≠ 0 ∧ ∀ q ∈ [r.1,r.2.1,r.2.2], ∃ s ∈ V, r.1 &&& s = q) →
      values V f r.1 = 0) →
    (∀ s : V, f s ≠ 0 → s.val ∈ P) ∧ NegativeZeros (values V f)

/-- Zero extension to masks and the upper incidence transform on progressions. -/
private def b (V : Finset ℕ) (f : V → ℚ) (t : ℕ) : ℚ :=
  if h : t ∈ V then f ⟨t,h⟩ else 0

private def upper (g : ℕ → ℚ) (q : ℕ) : ℚ :=
  ∑ t ∈ P.toFinset with q &&& t = q, g t

private def Supported (V : Finset ℕ) (g : ℕ → ℚ) : Prop :=
  ∀ t : ℕ, g t ≠ 0 → t ∈ V

private def FiveOnly (g : ℕ → ℚ) : Prop :=
  ∀ q ∈ P, q ∉ five → upper g q = 0

/-- Eliminate the records by descending superset sums, using only exact witnesses. -/
private def Elimination : Prop :=
  ∀ (V : Finset ℕ) (g : ℕ → ℚ), Supported V g →
    (∀ q ∈ base, upper g q = 0) → NegativeZeros (upper g) →
    (∀ r ∈ R, E V r → upper g r.1 = 0) → FiveOnly g

/-- Invert the fifteen remaining columns and exclude their support by nonstar. -/
private def Inversion : Prop :=
  ∀ (V : Finset ℕ) (g : ℕ → ℚ), Meets V → Nonstar V → Supported V g →
    FiveOnly g → ∀ t ∈ P, g t = 0

private theorem b_supported (V : Finset ℕ) (f : V → ℚ) : Supported V (b V f) := by
  intro t ht
  by_contra h
  exact ht (by rw [b, dif_neg h])

private theorem b_apply (V : Finset ℕ) (f : V → ℚ) (s : V) : b V f s.val = f s := by
  rw [b, dif_pos s.property]

/-- Once the diagonal has removed the other rows, the two transforms coincide. -/
private theorem values_eq_upper (V : Finset ℕ) (f : V → ℚ)
    (hs : ∀ s : V, f s ≠ 0 → s.val ∈ P) : values V f = upper (b V f) := by
  funext q
  let g := fun t : ℕ => if q &&& t = q then b V f t else 0
  have supp (t : ℕ) (ht : g t ≠ 0) : t ∈ V ∧ t ∈ P.toFinset := by
    have hb : b V f t ≠ 0 := by
      intro he
      exact ht (by simp [g, he])
    have hv := b_supported V f t hb
    have hf : f ⟨t,hv⟩ ≠ 0 := fun he => hb ((b_apply V f ⟨t,hv⟩).trans he)
    exact ⟨hv, List.mem_toFinset.mpr (hs ⟨t,hv⟩ hf)⟩
  calc
    values V f q = ∑ s : V, g s.val := by
      unfold values
      apply Finset.sum_congr rfl
      intro s _
      unfold g
      rw [b_apply]
    _ = ∑ t ∈ V, g t := Finset.sum_coe_sort V g
    _ = ∑ t ∈ P.toFinset, g t := by
      apply Finset.sum_congr_of_eq_on_inter
      · intro t _ ht
        exact Classical.byContradiction fun h => ht (supp t h).2
      · intro t _ ht
        exact Classical.byContradiction fun h => ht (supp t h).1
      · intro _ _ _
        rfl
    _ = upper (b V f) q := by rw [upper, Finset.sum_filter]

/-- The coordinate list counts records with both witnesses just once. -/
private noncomputable def columns (V : Finset ℕ) : List ℕ :=
  base ++ (active V).map Prod.fst

private noncomputable def incidence (V : Finset ℕ) :
    (V → ℚ) →ₗ[ℚ] (Fin (columns V).length → ℚ) :=
  LinearMap.pi (φ := fun _ : Fin (columns V).length => ℚ)
    (fun i => z V ((columns V).get i))

private theorem incidence_injective (signed : SignedStep) (elim : Elimination) (invert : Inversion)
    (hc : MeetClosed) (hd : Diagonal) (V : Finset ℕ)
    (hb : ∀ s ∈ V, s < 8192) (hm : Meets V) (hn : Nonstar V) :
    Function.Injective (incidence V) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro f hf
  have hz : ∀ q ∈ columns V, values V f q = 0 := by
    intro q hq
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hq
    rw [values, ← z_apply]
    exact congrFun hf i
  unfold columns at hz
  have hbase : ∀ q ∈ base, values V f q = 0 :=
    fun q hq => hz q (List.mem_append.mpr (Or.inl hq))
  have hr (r : Record) (h : r ∈ R) (hy : W V r ∨ E V r) : values V f r.1 = 0 := by
    have ha : r ∈ active V := by
      unfold active
      exact List.mem_filter.mpr ⟨h, decide_eq_true hy⟩
    exact hz _ (List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨r, ha, rfl⟩)))
  have mixed : ∀ r ∈ groups,
      (r.2.1 ≠ 0 ∧ ∀ q ∈ [r.1,r.2.1,r.2.2], ∃ s ∈ V, r.1 &&& s = q) →
      values V f r.1 = 0 := by
    intro r h hw
    unfold groups at h
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp h
    exact hr t (List.mem_filter.mp ht).1 (.inl hw)
  obtain ⟨hs, hneg⟩ := signed hc hd V hb hm f hbase mixed
  have he : ∀ r ∈ R, E V r → values V f r.1 = 0 :=
    fun r h hy => hr r h (.inr hy)
  rw [values_eq_upper V f hs] at hbase hneg he
  have hv := b_supported V f
  have h5 := elim V (b V f) hv hbase hneg he
  have hzero := invert V (b V f) hm hn hv h5
  funext s
  change f s = 0
  by_contra h
  exact h ((b_apply V f s).symm.trans (hzero s.val (hs s h)))

private theorem rank_bound (V : Finset ℕ) (hi : Function.Injective (incidence V)) :
    V.card ≤ 79 + (active V).length := by
  have h := LinearMap.finrank_le_finrank_of_injective hi
  have hlen : base.length = 79 := by decide
  rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_coe, Fintype.card_fin] at h
  rw [columns, List.length_append, List.length_map, hlen] at h
  exact h

/- Each statement here is self-contained. B lists the fixed columns, N the
unpaired negatives, G the mixed triples, F the five-term masks and M all
progressions including zero. Only the elimination step needs the full records L. -/
def H1 : Prop :=
  let G : List (ℕ × ℕ × ℕ) :=
    [(127,73,85),(254,146,170),(508,292,340),(1016,584,680),(2032,1168,1360),
    (2047,1057,1365),(4064,2336,2720),(4094,2114,2730),(5461,4161,4369),(8128,4672,5440),
    (8188,4228,5460)]
  let B : List ℕ := 0 :: (List.range 13).flatMap (fun j => (List.range j).map fun i => 2^j + 2^i)
  let N : List ℕ :=
    [1,2,4,8,16,32,64,128,256,512,1024,2048,4096,7,14,21,28,42,56,84,112,168,224,273,336,448,
    546,672,896,1092,1344,1792,2184,2688,3584,4368,5376,7168,15,30,60,120,240,480,585,
    960,1170,1920,2340,3840,4680,7680,63,126,252,504,1008,2016,4032,8064,255,510,1020,
    2040,4080,8160,4095,8190]
  let F : List ℕ := [31,62,124,248,341,496,682,992,1364,1984,2728,3968,4681,5456,7936]
  let M := B ++ N ++ G.flatMap (fun r => [r.1,r.2.1,r.2.2]) ++ F ++
    [511,1022,2044,4088,8176,1023,2046,4092,8184,8191]
  let d := fun s : ℕ =>
    let a := fun q : ℕ => if q &&& s = q then (1 : ℤ) else 0
    (B.map a).sum + (G.map fun r => a r.1 - a r.2.1 - a r.2.2).sum - (N.map a).sum
  let e := fun S : Finset ℕ => Finset.equivBitIndices.symm S / 2
  (∀ S : Finset ℕ, S ⊆ Finset.Icc 1 13 → IsAP S → e S ∈ M ∧ e S ≠ 0) ∧
  (∀ p ∈ M, ∀ q ∈ M, p &&& q ∈ M) ∧
  (∀ s : ℕ, s < 8192 → 0 ≤ d s ∧ (d s = 0 ↔ s ∈ M ∧ s ≠ 0))

def H2 : Prop :=
  let G : List (ℕ × ℕ × ℕ) :=
    [(127,73,85),(254,146,170),(508,292,340),(1016,584,680),(2032,1168,1360),
    (2047,1057,1365),(4064,2336,2720),(4094,2114,2730),(5461,4161,4369),(8128,4672,5440),
    (8188,4228,5460)]
  let B : List ℕ := 0 :: (List.range 13).flatMap (fun j => (List.range j).map fun i => 2^j + 2^i)
  let N : List ℕ :=
    [1,2,4,8,16,32,64,128,256,512,1024,2048,4096,7,14,21,28,42,56,84,112,168,224,273,336,448,
    546,672,896,1092,1344,1792,2184,2688,3584,4368,5376,7168,15,30,60,120,240,480,585,
    960,1170,1920,2340,3840,4680,7680,63,126,252,504,1008,2016,4032,8064,255,510,1020,
    2040,4080,8160,4095,8190]
  let F : List ℕ := [31,62,124,248,341,496,682,992,1364,1984,2728,3968,4681,5456,7936]
  let M := B ++ N ++ G.flatMap (fun r => [r.1,r.2.1,r.2.2]) ++ F ++
    [511,1022,2044,4088,8176,1023,2046,4092,8184,8191]
  let d := fun s : ℕ =>
    let a := fun q : ℕ => if q &&& s = q then (1 : ℤ) else 0
    (B.map a).sum + (G.map fun r => a r.1 - a r.2.1 - a r.2.2).sum - (N.map a).sum
  (∀ p ∈ M, ∀ q ∈ M, p &&& q ∈ M) →
  (∀ s : ℕ, s < 8192 → 0 ≤ d s ∧ (d s = 0 ↔ s ∈ M ∧ s ≠ 0)) →
  ∀ V : Finset ℕ, (∀ s ∈ V, s < 8192) → (∀ s ∈ V, ∀ t ∈ V, s ≠ t → s &&& t ∈ M ∧ s &&& t ≠ 0) →
  ∀ f : V → ℚ,
    let v := fun q : ℕ => ∑ s : V, if q &&& s.val = q then f s else 0
    (∀ q ∈ B, v q = 0) →
    (∀ r ∈ G, (r.2.1 ≠ 0 ∧ ∀ q ∈ [r.1,r.2.1,r.2.2], ∃ s ∈ V, r.1 &&& s = q) → v r.1 = 0) →
    (∀ s : V, f s ≠ 0 → s.val ∈ M) ∧
    ((∀ q ∈ N, v q = 0) ∧
      ∀ r ∈ G, (v r.2.1 = 0 ∨ v r.2.2 = 0) ∧
        (v r.1 = 0 → v r.2.1 = 0 ∧ v r.2.2 = 0))

def H3 : Prop :=
  let L : List (ℕ × ℕ × ℕ × ℕ × List ℕ) :=
    [(127,73,85,126,[73,85,341,585,4681]),(254,146,170,252,[146,170,682,1170]),
    (508,292,340,504,[292,340,341,1364,2340]),
    (1016,584,680,1008,[584,585,680,682,2728,4680,4681]),
    (2032,1168,1360,2016,[1168,1170,1360,1364,1365,5456]),
    (2047,1057,1365,2047,[1057,1365]),(4064,2336,2720,4032,[2336,2340,2720,2728,2730]),
    (4094,2114,2730,4094,[2114,2730]),(5461,4161,4369,5460,[4161,4369,4681]),
    (8128,4672,5440,8064,[4672,4680,4681,5440,5456,5460,5461]),
    (8188,4228,5460,8188,[4228,5460,5461]),(511,0,0,510,[273,341,4369]),
    (1022,0,0,1020,[546,682]),(1023,0,0,1023,[585,4681]),
    (2044,0,0,2040,[1092,1364,1365]),(2046,0,0,2046,[1170]),
    (4088,0,0,4080,[2184,2728,2730]),(4092,0,0,4092,[2340]),
    (8176,0,0,8160,[4368,4369,5456,5460,5461]),(8184,0,0,8184,[4680,4681]),
    (8191,0,0,8191,[8191])]
  let G := (L.filter fun r => r.2.1 != 0).map fun r => (r.1,r.2.1,r.2.2.1)
  let B : List ℕ := 0 :: (List.range 13).flatMap (fun j => (List.range j).map fun i => 2^j + 2^i)
  let N : List ℕ :=
    [1,2,4,8,16,32,64,128,256,512,1024,2048,4096,7,14,21,28,42,56,84,112,168,224,273,336,448,
    546,672,896,1092,1344,1792,2184,2688,3584,4368,5376,7168,15,30,60,120,240,480,585,
    960,1170,1920,2340,3840,4680,7680,63,126,252,504,1008,2016,4032,8064,255,510,1020,
    2040,4080,8160,4095,8190]
  let F : List ℕ := [31,62,124,248,341,496,682,992,1364,1984,2728,3968,4681,5456,7936]
  let M := B ++ N ++ G.flatMap (fun r => [r.1,r.2.1,r.2.2]) ++ F ++
    [511,1022,2044,4088,8176,1023,2046,4092,8184,8191]
  ∀ (V : Finset ℕ) (g : ℕ → ℚ),
    let v := fun q : ℕ => ∑ t ∈ M.toFinset with q &&& t = q, g t
    (∀ t : ℕ, g t ≠ 0 → t ∈ V) →
    (∀ q ∈ B, v q = 0) →
    ((∀ q ∈ N, v q = 0) ∧
      ∀ r ∈ G, (v r.2.1 = 0 ∨ v r.2.2 = 0) ∧
        (v r.1 = 0 → v r.2.1 = 0 ∧ v r.2.2 = 0)) →
    (∀ r ∈ L, (r.1 ∈ V ∧ r.2.2.2.1 ∈ V ∧ ∃ s ∈ r.2.2.2.2, s ∈ V) → v r.1 = 0) →
    ∀ q ∈ M, q ∉ F → v q = 0

def H4 : Prop :=
  let G : List (ℕ × ℕ × ℕ) :=
    [(127,73,85),(254,146,170),(508,292,340),(1016,584,680),(2032,1168,1360),
    (2047,1057,1365),(4064,2336,2720),(4094,2114,2730),(5461,4161,4369),(8128,4672,5440),
    (8188,4228,5460)]
  let B : List ℕ := 0 :: (List.range 13).flatMap (fun j => (List.range j).map fun i => 2^j + 2^i)
  let N : List ℕ :=
    [1,2,4,8,16,32,64,128,256,512,1024,2048,4096,7,14,21,28,42,56,84,112,168,224,273,336,448,
    546,672,896,1092,1344,1792,2184,2688,3584,4368,5376,7168,15,30,60,120,240,480,585,
    960,1170,1920,2340,3840,4680,7680,63,126,252,504,1008,2016,4032,8064,255,510,1020,
    2040,4080,8160,4095,8190]
  let F : List ℕ := [31,62,124,248,341,496,682,992,1364,1984,2728,3968,4681,5456,7936]
  let M := B ++ N ++ G.flatMap (fun r => [r.1,r.2.1,r.2.2]) ++ F ++
    [511,1022,2044,4088,8176,1023,2046,4092,8184,8191]
  ∀ (V : Finset ℕ) (g : ℕ → ℚ),
    let v := fun q : ℕ => ∑ t ∈ M.toFinset with q &&& t = q, g t
    (∀ s ∈ V, ∀ t ∈ V, s ≠ t → s &&& t ∈ M ∧ s &&& t ≠ 0) →
    (∀ i : ℕ, ¬ ∀ s ∈ V, s.testBit i = true) →
    (∀ t : ℕ, g t ≠ 0 → t ∈ V) →
    (∀ q ∈ M, q ∉ F → v q = 0) → ∀ t ∈ M, g t = 0

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2607_23004_R1_H4_R1_H2_R1.H1 := by
  intro cert signed elim invert A hA hn
  obtain ⟨enumerated, hc, hd⟩ : Enumerated ∧ MeetClosed ∧ Diagonal := cert
  let V := A.image enc
  suffices h : A.card ≤ 79 + (active V).length by
    refine h.trans (le_of_eq ?_)
    unfold active
    refine congrArg (fun l : List Record => 79 + l.length) ?_
    apply List.filter_congr
    intro r _
    exact decide_eq_decide.mpr Iff.rfl
  have hcard : V.card = A.card := Finset.card_image_of_injOn (enc_injOn hA)
  have hb : ∀ s ∈ V, s < 8192 := by
    intro s hs
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hs
    exact enc_lt (Finset.mem_powerset.mp (hA.1 hS))
  have hm : Meets V := by
    intro s hs t ht hst
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp ht
    have hne : S ≠ T := fun he => hst (congrArg enc he)
    have hsub : S ∩ T ⊆ Finset.Icc 1 13 :=
      fun _ h => Finset.mem_powerset.mp (hA.1 hS) (Finset.mem_inter.mp h).1
    rw [← enc_inter]
    exact enumerated _ hsub (hA.2 S hS T hT hne)
  have hns : Nonstar V := by
    intro i h
    apply hn
    refine ⟨i + 1, ?_⟩
    intro S hS
    exact (enc_bit S i).mp (h _ (Finset.mem_image.mpr ⟨S, hS, rfl⟩))
  rw [← hcard]
  exact rank_bound V (incidence_injective signed elim invert hc hd V hb hm hns)

end OMA.R_arxiv_2607_23004_R1_H4_R1_H2_R1_H1_R1
