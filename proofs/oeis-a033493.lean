import OMAStatements.S_oeis_a033493

/-!
For a first-hit trajectory, equal eleven-step images cannot occur at distinct
indices at least eleven steps from the end. Encode each term by its block of
2048 and the affine map of its low bits. This gives distinct, inexpensive
integer labels and hence a quadratic lower bound for the trajectory sum.

For k ≥ 1200 there are L = k-10 distinct labels; their sum is at least
L(L-1)/2. Individually they satisfy 2048 * code(x) ≤ 1000*x + 5000.
For shorter paths we check starts through 2400. Every larger start has
a successor greater than 72, where the inductive inequality is strict.

The packed certificate below can be reconstructed by visiting residues
0,...,2047 in order. Starting at (2048,r), update the coefficient and offset
of the affine function eleven times. Give each new pair the next label,
starting at zero. Pack the labels into consecutive ten-bit fields, low field
first, and their first representative residues into eleven-bit fields.
The kernel checks the resulting tables against the actual Collatz map.
-/

open Finset Function OMA.S_oeis_a033493

namespace TrajectorySum

private abbrev T := collatz

private def slope : ℕ → ℕ → ℕ
  | 0, _ => 1
  | j+1, r => (if r % 2 = 0 then 1 else 6) * slope j (T r)

private theorem affine (j r q : ℕ) :
    T^[j] (2^j*q+r) = slope j r * q + T^[j] r := by
  induction j generalizing q r with
  | zero => simp [slope]
  | succ j ih =>
    rw [iterate_succ_apply, iterate_succ_apply]
    by_cases e : r % 2 = 0
    · have h : T (2^(j+1)*q+r) = 2^j*q+T r := by
        have he : (2^(j+1)*q+r)%2 = 0 := by
          rw [pow_succ, Nat.mul_right_comm (2^j) 2 q]
          omega
        simp only [T, collatz, if_pos he, if_pos e]
        rw [pow_succ, Nat.mul_right_comm (2^j) 2 q]
        omega
      rw [h, ih]
      simp [slope, e]
    · have h : T (2^(j+1)*q+r) = 2^j*(6*q)+T r := by
        have he : (2^(j+1)*q+r)%2 ≠ 0 := by
          rw [pow_succ, Nat.mul_right_comm (2^j) 2 q]
          omega
        simp only [T, collatz, if_neg he, if_neg e]
        rw [pow_succ]
        ring
      rw [h, ih]
      simp [slope, e]
      ring

private theorem slope_last (j r : ℕ) :
    slope (j+1) r = (if (T^[j] r) % 2 = 0 then 1 else 6) * slope j r := by
  induction j generalizing r with
  | zero => rfl
  | succ j ih =>
    have hL : slope (j+1+1) r = (if r % 2 = 0 then 1 else 6) * slope (j+1) (T r) := rfl
    have hR : slope (j+1) r = (if r % 2 = 0 then 1 else 6) * slope j (T r) := rfl
    rw [hL, hR, ih (T r), iterate_succ_apply]
    ring

private theorem slope_half (j r : ℕ) (ha : (slope j r) % 2 = 0) :
    slope (j+1) (r+2^j) = slope (j+1) r := by
  rw [slope_last j (r+2^j), slope_last j r]
  have hT : T^[j] (r+2^j) = slope j r + T^[j] r := by
    simpa [Nat.mul_one, add_comm] using affine j r 1
  have hA : slope j (r+2^j) = slope j r := by
    have h1 := affine j (r+2^j) 1
    have g1 := affine j r 2
    simp only [Nat.mul_one] at h1
    have harg : 2^j*2+r = 2^j+(r+2^j) := by ring
    rw [harg] at g1
    omega
  rw [hA, hT]
  have hparity : (slope j r + T^[j] r) % 2 = (T^[j] r) % 2 := by
    rw [Nat.add_mod, ha, Nat.zero_add]
    exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by norm_num))
  by_cases hb : (T^[j] r) % 2 = 0
  · have hb' : (slope j r + T^[j] r) % 2 = 0 := by rw [hparity, hb]
    simp only [if_pos hb, if_pos hb', one_mul]
  · have hb' : (slope j r + T^[j] r) % 2 ≠ 0 := by rw [hparity]; exact hb
    simp only [if_neg hb, if_neg hb']

private theorem affine_half (j r q : ℕ) (ha : (slope j r) % 2 = 0) :
    T^[j+1] (2^(j+1)*q+(r+2^j)) = T^[j+1] (2^(j+1)*q+r) + slope (j+1) r / 2 := by
  have hlow := affine j r (2*q)
  have hhigh := affine j r (2*q+1)
  have hpow : 2^j*(2*q) = 2^(j+1)*q := by rw [pow_succ]; ring
  have hpow' : 2^j*(2*q+1)+r = 2^(j+1)*q+(r+2^j) := by rw [pow_succ]; ring
  rw [hpow] at hlow
  rw [hpow'] at hhigh
  simp only [iterate_succ_apply']
  rw [hlow, hhigh, slope_last j r]
  have hTe (x : ℕ) (hx : x % 2 = 0) : T x = x / 2 := by
    simp only [T, collatz, if_pos hx]
  have hTo (x : ℕ) (hx : x % 2 ≠ 0) : T x = 3 * x + 1 := by
    simp only [T, collatz, if_neg hx]
  have hpar (m : ℕ) : (slope j r * m + T^[j] r) % 2 = (T^[j] r) % 2 := by
    rw [Nat.add_mod, Nat.mul_mod, ha, Nat.zero_mul, Nat.zero_mod, Nat.zero_add]
    exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by norm_num))
  by_cases hb : (T^[j] r) % 2 = 0
  · have he1 : (slope j r * (2*q) + T^[j] r) % 2 = 0 := by rw [hpar (2*q), hb]
    have he2 : (slope j r * (2*q+1) + T^[j] r) % 2 = 0 := by rw [hpar (2*q+1), hb]
    rw [hTe _ he2, hTe _ he1, if_pos hb]
    have h1 : slope j r * (2*q+1) + T^[j] r = 2*(slope j r * q) + (slope j r + T^[j] r) := by ring
    have h2 : slope j r * (2*q) + T^[j] r = 2*(slope j r * q) + T^[j] r := by ring
    rw [h1, h2]
    generalize hX : slope j r * q = X
    omega
  · have ho1 : (slope j r * (2*q) + T^[j] r) % 2 ≠ 0 := by rw [hpar (2*q)]; exact hb
    have ho2 : (slope j r * (2*q+1) + T^[j] r) % 2 ≠ 0 := by rw [hpar (2*q+1)]; exact hb
    rw [hTo _ ho2, hTo _ ho1, if_neg hb]
    have h1 : 3 * (slope j r * (2*q+1) + T^[j] r) + 1 = 6*(slope j r * q) + (3*slope j r + (3*T^[j] r + 1)) := by ring
    have h2 : 3 * (slope j r * (2*q) + T^[j] r) + 1 = 6*(slope j r * q) + (3*T^[j] r + 1) := by ring
    rw [h1, h2]
    generalize hX : slope j r * q = X
    omega

private def labels : ℕ := 0xf87bfddeef6fafd9ebf57abd1e8f4fa7c1e8f3f9bcde6f2f83c9e0f1f8bc5e2e8f47c3e0eff7fb9dcef773bbdcedf6fa3d1ed76bb3d1ec763abd5ebf57add5ea6cb65b2e9f4fa5d1e873f9dcee6f2799c9e5f2f93c9e572b95c9e471f8fc7e36cb8bb2e270f87c3e170b83b2e06ff7fbfdf6eb7bbade6f375baddeef77badcee6eb75dc5d76f75db6d76bb5da6d367b2d8ec35fafd76b35bacd5eaf45a2d56ab45a2d4ea351a8d3e8b4da2d2e9349a4d269347a2d0e873d9ed067b3f9ecee76eb75ce6733775cd66b3198cb6633398cbe5b2d96cae570b75ca64f2190c96432390c7e3f0b85c763b1d85c6e33198cc5e171585c4e231188c3e1f0d85c260f0783c15fb037ec0602fd7ebfdfef57ebedf6f57abe5eaf77abcde2f178bbddeed75ba5cee572b8dbee16fb75bad96cb6db6c96cb5daad56ab4d92d164b3d9acd66aad56cb64b1d8ec160b1582c360afd7eab55af57abb55ae572b158add62b558acd62b158abd5ead55aa54ea552a8d36a14da7d3e9b4da753a9d4da652e974ba53e692f9a451e8f47a351a8af9a250e8743a14fe833f9dcee7f3fa0502813f9f4fa773b9ecee793b9d4e673399c4e26ef99b4d6693499cc66531984c25d2e97cbe312e96cb2592c95c62551894ca25128944a24f189349a472392c8e49239148a311890c8641188fc7e3b1d8dc763d1d8e46e371b8d46a33188bc5a27138ac4e29138944a130988c4623098843e1f0f874261b098642e170b8140a15098441e0f078340a0b0282412050281c0dfd0280c05fcfe803f9fefe7ebf1f8fc7dbedf4f97c3ddecf67abcde8f3793c9e0f078bc5d0f077bb9dcee76ba1d8e875ba9d4ea6cb65d2e873b9dc8e473391cae471b8db2d971389c2d970381badd6fb75bcdd6e2e572b96db6db4d96c35dacd66ab45a8d169b4da2d169349a4d16833d9ecf672e59ab96632d96cb6532992b96431d8ec7633098ac26231184c261b0d86c260b057cbe602f97ebe5eaf178bc5daed74b95c2dd6cb65aacd68b3592c952a958ac552a9582bd5eaf572a55aa9562ad56ab55aad54a9542a14aa553a954ca552290f87c51a8d447c50a853e9f4ea7d409f4f2753a9d4e271187c4da692e974ca5d30974b259188c4aa552a8c4a24d269349231228c4823d1e8f472391a8c45a29148a44a15108543a1d0a8543219028542211028141a050481401fcfe7f3f1f8fa7c3d9e8f2793c1d8ee763a9d4e6733a1d0d673391c4e271381acde6b371b4da6d1f0f8d86b351a8ce673499cd067331987c3e32994c83e3198cbe5f3117cc25f3017cbe5f2f178ba3e2e16cb45a2c954b0552b95caa552b158ac552a14ca653290f8a23e2813c9e4f271389a3e2612c964b2511c92472190c8e472412090472311886432290c8843211048241201007e3e1e8f0763b1d0e072381b8dc6a351b0d83e351a0cc66331907c621f180bc5e2f178bc5c1f168b4542a160a8562a148a43e1f140a04e1f130984824110904a2411888442210884401f0f074341a0e068361a0c86420100c06030100b8582c160a8402810098482412048242210078381c0e0682418090582c1209050280a09040200a05038140c050200c0603010080200

private def representatives : ℕ := 0x3ffffbfcfeff9fe3f6fcbf0fbfecfafe9f9fe4f87e0f7bdbf67d8f5bd2f47cef2fc9f23c7f0bc1f03bfefbbceefb9edbb1ec3afeb3abea7a7e93a2e879fe739be6796e4790e3b8be2787e1382e0780dff7edf37bde778ddb72dbf6cdaf69d9f62d8760d7b5bd6758d5b52d474ed2748d1f44d0b3fcfb3bce738cdb31cbf2ccaf29c9f24c8b21c831fc731bc6716c4b10c3b0bc2708c1f04c0b01c02ffbfafcbeef9be2f6bcaf0bbeecbaee9b9ee4b86e0b7adbb66d8b5ad2b46ceb2ec9b1ec4b0ac1b02bfafabcaeeb9adab1ac2afab2abaa6a7a92a2a869fa729ba6691a428ea2e89a2287a1282a067f9fa7c9ee799e2769ca709be6c9ae6999e629865e96e599625694a5193a499224791242906408fe3e8ee398e2368c62f8b22b8a627892218821f8721b8661684a1083a0b8260881e0480a01801ff7f9fc7edf97e1f67c9f07bdec7ade979de4785e0779db765d8759d2745ce72dc9721c7709c1701bf6f9bc6edb96d9b16c1af6b1ab6a5a7691a26859f6719b66596645906398b6258861d84609816017f5f97c5ed795e1765c96f5b16b5a567589615815e56d5956156549515394952147511424fd3e4ed394e1364c52f4b12b4a527491224852047d1c46d19459124410e42d094210741102405003fcfe3f0fb3e4f83d8f23c0ef3b0eb3a4e7390e1380de36cd9360d6348d1338cb324c7310c2304bf2f8bc2ecb92d8b12c0af2b0ab2a4a7290a22849f2709b264912408e22c892208721082204801fc7e1f07b1e4781d8721c06f1b06b1a467188611785b16458158521444e1244811c44108411003f0f83b0e4380d8310bc2c0ac2909c240842007c1c06c19058120400e02c09020070100200400

private def tagLo (r : ℕ) := ((labels >>> (9*r)) % 512) % 497
private def repLo (l : ℕ) := (representatives >>> (10*l)) % 1024

private def tag (r : ℕ) :=
  if r < 1024 then tagLo r else tagLo (r-1024) + 497

private def rep (l : ℕ) :=
  if l < 497 then repLo l else repLo (l-497) + 1024

private def Block (P : ℕ → Prop) (a e : ℕ) := ∀ i : Fin (2^e), P (a+i.val)

private theorem join {P : ℕ → Prop} {a e : ℕ} (left : Block P a e)
    (right : Block P (a+2^e) e) : Block P a (e+1) := by
  intro i
  have bound : i.val < 2^e * 2 := lt_of_lt_of_eq i.isLt (pow_succ 2 e)
  by_cases h : i.val < 2^e
  · exact left ⟨i.val,h⟩
  · have hi : i.val-2^e < 2^e := by omega
    have eqn : a+2^e+(i.val-2^e) = a+i.val := by omega
    simpa only [eqn] using right ⟨_,hi⟩

private def goodLabel (r : ℕ) : Prop :=
    tag r < 1000 ∧ 2048*tag r ≤ 1000*r+5000 ∧
    slope 11 r = slope 11 (rep (tag r)) ∧
    T^[11] r = T^[11] (rep (tag r))

private theorem slope10_even : ∀ r : Fin 1024, r.val ≠ 0 → (slope 10 r.val) % 2 = 0 := by
  decide +kernel

private theorem slope11_even : ∀ r : Fin 1024, r.val ≠ 0 → (slope 11 r.val) % 2 = 0 := by
  decide +kernel

private theorem lowRoot : Block goodLabel 0 10 := by
  iterate 5 (all_goals apply join)
  all_goals unfold Block goodLabel; decide +kernel

private theorem labelRoot : Block goodLabel 0 11 := by
  apply join lowRoot
  intro i
  obtain ⟨u, hu⟩ := i
  norm_num at hu ⊢
  have hlow := lowRoot ⟨u, hu⟩
  simp only [Nat.zero_add] at hlow
  by_cases hu0 : u = 0
  · subst u
    unfold goodLabel
    decide +kernel
  · unfold goodLabel at hlow ⊢
    have htagLo_lt : tagLo u < 497 := by
      unfold tagLo
      exact Nat.mod_lt _ (by norm_num)
    have htag_u : tag u = tagLo u := by
      unfold tag; simp [hu]
    have hrep_low : rep (tagLo u) = repLo (tagLo u) := by
      unfold rep; simp [htagLo_lt]
    have htag_high : tag (1024 + u) = tagLo u + 497 := by
      unfold tag
      have hnot : ¬ (1024 + u < 1024) := by omega
      have hsub : 1024 + u - 1024 = u := by omega
      simp [hnot, hsub]
    have hrep_high : rep (tagLo u + 497) = repLo (tagLo u) + 1024 := by
      unfold rep
      have hnot : ¬ (tagLo u + 497 < 497) := by omega
      have hsub : tagLo u + 497 - 497 = tagLo u := by omega
      simp [hnot, hsub]
    rw [htag_u, hrep_low] at hlow
    rw [htag_high, hrep_high]
    rcases hlow with ⟨_, hineq, hsLo, hTLo⟩
    have hs10u : (slope 10 u) % 2 = 0 := slope10_even ⟨u, hu⟩ hu0
    have hs11u : (slope 11 u) % 2 = 0 := slope11_even ⟨u, hu⟩ hu0
    have hs0 : slope 11 0 = 1 := by decide
    have hl0 : repLo (tagLo u) ≠ 0 := by
      intro hlzero
      rw [hlzero, hs0] at hsLo
      rw [hsLo] at hs11u
      omega
    have hs10l : (slope 10 (repLo (tagLo u))) % 2 = 0 :=
      slope10_even ⟨repLo (tagLo u), by unfold repLo; exact Nat.mod_lt _ (by norm_num)⟩ hl0
    have hsl_u := slope_half 10 u hs10u
    have hsl_l := slope_half 10 (repLo (tagLo u)) hs10l
    have haf_u := affine_half 10 u 0 hs10u
    have haf_l := affine_half 10 (repLo (tagLo u)) 0 hs10l
    norm_num only [Nat.mul_zero, Nat.zero_add] at hsl_u hsl_l haf_u haf_l
    have hcomm : 1024 + u = u + 1024 := by omega
    refine ⟨by omega, by omega, ?_, ?_⟩
    · rw [hcomm, hsl_u, hsl_l]
      exact hsLo
    · rw [hcomm, haf_u, haf_l, ← hsLo, ← hTLo]

private theorem table (i : Fin 2048) : goodLabel i.val := by
  simpa only [Nat.zero_add] using labelRoot i

private def code (x : ℕ) := 1000*(x/2048) + tag (x%2048)

private theorem code_le (x : ℕ) : 2048*code x ≤ 1000*x+5000 := by
  have h := (table ⟨x%2048, by omega⟩).2.1
  dsimp only at h
  unfold code
  omega

private theorem decode {x y : ℕ} (h : code x = code y) : T^[11] x = T^[11] y := by
  have hx := table ⟨x%2048, by omega⟩
  have hy := table ⟨y%2048, by omega⟩
  change goodLabel (x%2048) at hx
  change goodLabel (y%2048) at hy
  unfold goodLabel at hx hy
  unfold code at h
  have hq : x/2048 = y/2048 := by omega
  have ht : tag (x%2048) = tag (y%2048) := by omega
  have expand (n : ℕ) : T^[11] n =
      slope 11 (n%2048)*(n/2048) + T^[11] (n%2048) := by
    have eqn : 2^11*(n/2048)+n%2048 = n := by omega
    simpa only [eqn] using affine 11 (n%2048) (n/2048)
  rw [expand x, expand y, hx.2.2.1, hy.2.2.1, hx.2.2.2, hy.2.2.2, hq, ht]

private theorem distinct {n k i j : ℕ} (h : ReachesOneIn n k)
    (hi : i ≤ k) (hj : j ≤ k) (eqv : T^[i] n = T^[j] n) : i = j := by
  have impossible (a b : ℕ) (hlt : a < b) (hb : b ≤ k)
      (eqv : T^[a] n = T^[b] n) : False := by
    apply h.2 ((k-b)+a) (by omega)
    change T^[(k-b)+a] n = 1
    rw [iterate_add_apply, eqv, ← iterate_add_apply, Nat.sub_add_cancel hb]
    exact h.1
  rcases lt_trichotomy i j with lt | eq | gt
  · exact (impossible i j lt hj eqv).elim
  · exact eq
  · exact (impossible j i gt hi eqv.symm).elim

private theorem triangle (s : Finset ℕ) : s.card*(s.card-1) ≤ 2*∑ i ∈ s, i := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s ha ih =>
    have na : a ∉ s := fun h => (lt_irrefl a) (ha a h)
    have sub : s ⊆ range a := fun x hx => mem_range.mpr (ha x hx)
    have ca : s.card ≤ a := by simpa using card_le_card sub
    rw [card_insert_of_notMem na, sum_insert na]
    cases hc : s.card with
    | zero => simp [hc] at *
    | succ m => rw [hc] at ih ca; simp at ih ⊢; nlinarith

private theorem sum_scale (g : ℕ → ℕ) (a m : ℕ) :
    (∑ i ∈ range m, a*g i) = a*∑ i ∈ range m, g i := by
  induction m with
  | zero => simp
  | succ m ih => simp [sum_range_succ, ih, Nat.mul_add]

private theorem long_sum {n k : ℕ} (h : ReachesOneIn n k) (hk : 1200 ≤ k) :
    k^2 < trajSum n k := by
  let L := k-10
  let f := fun i => code (T^[i] n)
  have inj : Set.InjOn f (range L : Finset ℕ) := by
    intro i hi j hj eqv
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    have eq' := decode eqv
    rw [← iterate_add_apply, ← iterate_add_apply] at eq'
    have := distinct h (i := 11+i) (j := 11+j) (by dsimp [L] at hi'; omega)
      (by dsimp [L] at hj'; omega) eq'
    omega
  have tr := triangle ((range L).image f)
  rw [card_image_of_injOn inj, card_range, sum_image inj] at tr
  have weight := sum_le_sum (s := range L) (fun i _ => code_le (T^[i] n))
  simp only [sum_add_distrib, sum_scale, sum_const, card_range, Nat.nsmul_eq_mul] at weight
  have sub : range L ⊆ range (k+1) := range_mono (by dsimp [L]; omega)
  have total : (∑ i ∈ range L, T^[i] n) ≤ trajSum n k :=
    Finset.sum_le_sum_of_subset_of_nonneg sub (by intros; omega)
  have scaled : 2048*(L*(L-1)) ≤ 2*(1000*trajSum n k + L*5000) := by
    change L*(L-1) ≤ 2*∑ i ∈ range L, code (T^[i] n) at tr
    omega
  have e1 : L+10 = k := by dsimp [L]; omega
  -- The difference has positive coefficients in k - 1200.
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
  have lval : L = 1190+d := by omega
  have lm : L-1 = 1189+d := by omega
  rw [lm, lval, hd] at scaled
  rw [hd]
  nlinarith

-- A terminating calculation records its first hitting time and inclusive sum.
private def stats : ℕ → ℕ → Option (ℕ × ℕ)
  | 0, n => if n = 1 then some (0, 1) else none
  | fuel+1, n => if n = 1 then some (0, 1) else
      (stats fuel (T n)).map fun (k,s) => (k+1,n+s)

private theorem tail_hit {n k : ℕ} (h : ReachesOneIn n (k+1)) : ReachesOneIn (T n) k := by
  constructor
  · simpa only [iterate_succ_apply] using h.1
  · intro j hj
    simpa only [iterate_succ_apply] using h.2 (j+1) (by omega)

private theorem sum_step (n k : ℕ) : trajSum n (k+1) = n + trajSum (T n) k := by
  unfold trajSum
  rw [sum_range_succ']
  simp only [T, iterate_succ_apply, iterate_zero_apply]
  omega

private theorem stats_correct {n k fuel t s : ℕ} (h : ReachesOneIn n k)
    (eqv : stats fuel n = some (t,s)) : t=k ∧ s=trajSum n k := by
  induction fuel generalizing n k t s with
  | zero =>
    simp only [stats] at eqv
    split at eqv
    next hn =>
      have hk : k=0 := by
        by_contra! pos
        exact h.2 0 (by omega) (by simpa using hn)
      subst n; subst k
      simp [trajSum] at eqv ⊢
      omega
    next => contradiction
  | succ fuel ih =>
    by_cases hn : n=1
    · have hk : k=0 := by
        by_contra! pos
        exact h.2 0 (by omega) (by simpa using hn)
      subst n; subst k
      simp [stats, trajSum] at eqv ⊢
      omega
    · cases k with
      | zero => exact (hn (by simpa using h.1)).elim
      | succ k =>
        simp only [stats, if_neg hn] at eqv
        cases hh : stats fuel (T n) with
        | none => simp [hh] at eqv
        | some p =>
          obtain ⟨a,b⟩ := p
          obtain ⟨rfl,rfl⟩ := ih (tail_hit h) hh
          simp [hh, sum_step] at eqv ⊢
          omega

private def smallCheck (n : ℕ) : Bool :=
  if n=0 then true else
    match stats 200 n with
    | none => false
    | some (k,s) => decide ((s=k^2 ↔ n=3) ∧ (72<n → k^2<s))

-- A power-of-two block covers the finite range. Values above 2400 require no check.
private def goodStart (n : ℕ) : Prop := 2400 < n ∨ smallCheck n = true

private theorem startRoot : Block goodStart 0 12 := by
  iterate 7 (all_goals apply join)
  all_goals unfold Block goodStart; decide +kernel

private theorem finiteCheck (i : Fin 2401) : smallCheck i.val = true := by
  have r := startRoot ⟨i.val, by have := i.isLt; change _ < 4096; omega⟩
  change 2400 < 0+i.val ∨ smallCheck (0+i.val) = true at r
  simpa only [Nat.zero_add] using r.resolve_left (by have := i.isLt; omega)

private theorem small_start {n k : ℕ} (hn : 0<n) (hn' : n ≤ 2400)
    (h : ReachesOneIn n k) : (trajSum n k = k^2 ↔ n=3) ∧ (72<n → k^2<trajSum n k) := by
  have test := finiteCheck ⟨n, by omega⟩
  change smallCheck n = true at test
  unfold smallCheck at test
  rw [if_neg (by omega)] at test
  cases eqv : stats 200 n with
  | none => simp [eqv] at test
  | some p =>
    obtain ⟨a,b⟩ := p
    obtain ⟨rfl,rfl⟩ := stats_correct h eqv
    simpa only [eqv, decide_eq_true_eq] using test

private theorem short_sum {k n : ℕ} (hk : k < 1200) (hn : 0<n) (h : ReachesOneIn n k) :
    (trajSum n k = k^2 ↔ n=3) ∧ (72<n → k^2<trajSum n k) := by
  induction k generalizing n with
  | zero =>
    have eq : n=1 := by simpa using h.1
    exact small_start hn (by omega) h
  | succ k ih =>
    by_cases small : n ≤ 2400
    · exact small_start hn small h
    · have big : 72 < T n := by unfold T collatz; split <;> omega
      have lower := (ih (by omega) (by omega : 0<T n) (tail_hit h)).2 big
      have strict : (k+1)^2 < trajSum n (k+1) := by rw [sum_step]; nlinarith
      constructor <;> omega

end TrajectorySum

theorem OMA.solution : type_of% @OMA.S_oeis_a033493.main := by
  intro n k hn h
  by_cases hk : k < 1200
  · exact (TrajectorySum.short_sum hk hn h).1
  · have neq : n ≠ 3 := by
      intro eq
      subst n
      exact h.2 7 (by omega) (by decide)
    have hsum := TrajectorySum.long_sum h (by omega)
    omega
