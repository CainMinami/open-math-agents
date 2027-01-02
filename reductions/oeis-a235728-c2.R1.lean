import OMAStatements.S_oeis_a235728_c2

-- Credit: @kumagi
-- The exceptional witness k=153 was identified in the source and audited
-- independently by @izislesar. All finite certificates below use the kernel.

namespace OMA.R_oeis_a235728_c2_R1

open Finset OMA.S_oeis_a235728_c2

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 191 →
  (5 < n → 0 < a n) ∧ (a n = 1 ↔ n = 191)

/-- The stronger remaining question asks for two distinct values of m.
The finite part allows different k with the same value of m. -/
def H2 : Prop := ∀ n : ℕ, 191 < n →
  ∃ u v : ℕ, u ≠ v ∧ Good u ∧ Good v ∧
    (∃ k ∈ Ioo 0 (n-2), Nat.totient k + Nat.totient (n-k)/2 = u) ∧
    (∃ k ∈ Ioo 0 (n-2), Nat.totient k + Nat.totient (n-k)/2 = v)

lemma certify {m q : ℕ} (hq : q.Prime) (hc : Nat.count Nat.Prime q = m-1) :
    prime m = q := by
  unfold prime
  rw [← hc, Nat.nth_count hq]


/- P stores one prime per 12 bits, C one prefix count per byte.
The count recurrence and the matching index are checked separately. -/
set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
lemma classify (m : ℕ) (hm : m < 192) :
    Good m ↔ m ∈ ([3,5,9,11,20,36,41,54,98,105,114,135,189] : List ℕ) := by
  let P := fun i : ℕ => (0x48147f46946345d45544f44944544343f42d42742541b41940f4094073fd3fb3f53f13e53df3d73d13cb3c73b93b33ad3a93a139738f38b37737337136d35f35b35935534733d33b33733532b32931d3133053012f92f52ef2e72e32dd2d72cf2c52bd2b32ab2a52a129529328d28728328127726b26926525f25925725124b24123b23923322d22321d20b2091fd1f71f31eb1e71df1d31cf1cd1c91c11bb1b71b11af1a51a319919118d18517f17b17516f16716115d15b15114b13d13913713312511b11911510f10d1071010fb0f10ef0e90e50e30df0d30c70c50c10bf0b50b30ad0a70a309d09709508b08908307f07106d06b06706506105905304f04904704303d03b03502f02b02902501f01d01701301100d00b007005003002000 : ℕ) / 4096^i % 4096
  let S : List ℕ := [3,5,9,11,20,36,41,54,98,105,114,135,189]
  let C := fun i : ℕ => (0xbfbebebdbdbdbdbdbdbdbdbdbdbdbdbdbdbdbdbdbdbdbdbdbdbcbcbcbcbcbcbbbbbbbbbbbbbabababababababab9b9b9b9b9b9b8b8b8b8b8b8b7b7b7b7b6b6b5b5b5b5b4b4b4b4b4b4b4b4b4b4b4b4b4b4b4b4b4b4b3b3b3b3b3b3b2b2b1b1b1b1b1b1b1b1b1b1b0b0afafafafafafafafafafaeaeaeaeaeaeadadacacacacacacacacacacababaaaaaaaaaaaaa9a9a9a9a8a8a8a8a8a8a8a8a8a8a8a8a7a7a7a7a7a7a6a6a6a6a6a6a6a6a5a5a5a5a5a5a4a4a4a4a4a4a3a3a3a3a2a2a2a2a2a2a2a2a2a2a2a2a2a2a1a1a1a1a1a1a0a0a0a0a0a09f9f9f9f9e9e9e9e9e9e9e9e9d9d9d9d9d9d9d9d9d9d9c9c9c9c9c9c9c9c9b9b9b9b9a9a9a9a9a9a9a9a9a9a9a9a9a9a9a9a9a9a9a9a9999999998989797979796969696969696969696969696969595959594949393939392929292929292929292929292929191919191919191919190908f8f8f8f8e8e8d8d8d8d8d8d8d8d8d8d8c8c8b8b8b8b8b8b8b8b8b8b8b8b8a8a8a8a8a8a8a8a8a8a89898989898989898989898989898888888887878787878787878686868685858585858584848484848484848383838382828282828281818181818180808080808080807f7f7f7f7f7f7f7f7f7f7e7e7e7e7e7e7e7e7d7d7d7d7d7d7d7d7d7d7c7c7c7c7c7c7c7c7b7b7b7b7b7b7a7a7a7a7979797979797979797979797878777777777777767676767676757575757474737373737373737373737272727272727272727272727171707070706f6f6f6f6f6f6e6e6e6e6e6e6d6d6c6c6c6c6c6c6b6b6b6b6b6b6a6a6a6a6a6a6a6a6a6a69696969696968686767676767676666666666666565656565656565656564646464646463636363636363636363636363636363636362626161616161616161616161616060606060605f5f5f5f5e5e5e5e5e5e5e5e5d5d5d5d5c5c5c5c5c5c5c5c5b5b5b5b5b5b5b5b5b5b5b5b5a5a5a5a5959585858585757575757575757565656565656555555555454545454545353525252525252525252525151505050505050505050504f4f4f4f4f4f4f4f4e4e4e4e4d4d4d4d4d4d4d4d4c4c4c4c4c4c4b4b4b4b4a4a4a4a4a4a49494949494948484848484848484747474747474646464645454444444444444444444443434343434342424242424242424242424242424141414140403f3f3f3f3e3e3e3e3e3e3e3e3e3e3e3e3e3e3d3d3d3d3d3d3d3d3d3d3c3c3b3b3b3b3a3a3a3a3a3a3939383838383838373737373737363636363636353535353535353535353434333333333333323232323131303030302f2f2f2f2f2f2f2f2f2f2f2f2e2e2e2e2e2e2e2e2e2e2e2e2d2d2c2c2c2c2b2b2a2a2a2a2a2a2a2a2a2a29292828282828282727272727272626262625252525252524242424242423232222222222222222222221212020202020201f1f1f1f1e1e1e1e1e1e1e1e1e1e1e1e1e1e1d1d1d1d1c1c1b1b1b1b1a1a1919191918181818181818181717171717171616161615151515151514141313131312121212121211111010101010100f0f0f0f0f0f0e0e0e0e0d0d0c0c0c0c0b0b0b0b0b0b0a0a090909090909080808080707060606060505040404040303020201000000 : ℕ) / 256^i % 256
  have recur : ∀ a b : Fin 34, let i := a.val * 34 + b.val
      i < 1154 → C (i+1) = C i + if i.Prime then 1 else 0 := by
    dsimp only [C]
    simp only [Nat.prime_def_minFac]
    decide +kernel
  have count (i : ℕ) (hi : i ≤ 1154) : Nat.count Nat.Prime i = C i := by
    induction i with
    | zero => rw [Nat.count_zero]; rfl
    | succ j ih =>
      rw [Nat.count_succ, ih (by omega)]
      have h := recur ⟨j/34,by omega⟩ ⟨j%34,by omega⟩
      dsimp only at h
      rw [show j/34*34+j%34 = j by omega] at h
      exact (h (by omega)).symm
  have tab : ∀ i : Fin 192, let j := i.val
      ((2*j+1).Prime → (P j).Prime ∧ P j ≤ 1154 ∧ C (P j) = j-1) ∧
      (((2*j+1).Prime ∧ (j*(j+1)-P j).Prime ∧ (j*(j+1)+P j).Prime) ↔ j ∈ S) := by
    dsimp only [P,S,C]
    simp only [Nat.prime_def_minFac]
    decide +kernel
  obtain ⟨hp, he⟩ := tab ⟨m,hm⟩
  change Good m ↔ m ∈ S
  rw [← he]
  unfold Good
  by_cases h : (2*m+1).Prime
  · have hq := hp h
    rw [certify hq.1 ((count _ hq.2.1).trans hq.2.2)]
  · simp [h]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
lemma tables : H1 := by
  -- T stores totients as bytes, certified by the least-factor recurrence.
  let T := fun i : ℕ => (0xbe486c5ca03c90587848b430b25874507838ac546c409c30a6525050a2368440684e9c30783c6048962894485448703078465c308a2c884048426c28823054407e24643c503c6e20603a48385824703048286c246a343030662064283c2a6020482e3c2c48185828382a4018522836204e183c242824481846182c2042143020241e3c103a1c24182812341820142a102e1618142a0c28101812240c181014101e081c0c120c1408160a0c081206100808060c040a0406040602040202010100 : ℕ) / 256^i % 256
  have check : ∀ i : Fin 192, let j := i.val
      2 ≤ j → let p := j.minFac
      T j = (if p ∣ j/p then p else p-1) * T (j/p) := by
    dsimp only [T]
    decide +kernel
  have trueT (j : ℕ) (hj : j < 192) : j.totient = T j := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      by_cases low : 2 ≤ j
      · let p := j.minFac
        have hp : p.Prime := Nat.minFac_prime (by omega)
        have hd : j/p < j := Nat.div_lt_self (by omega) hp.one_lt
        have eq : p * (j/p) = j := Nat.mul_div_cancel' (Nat.minFac_dvd _)
        have ee : T j = (if p ∣ j/p then p else p-1) * T (j/p) := check ⟨j,hj⟩ low
        rw [ee, ← ih _ hd (by omega)]
        split
        next h => rw [← Nat.totient_mul_of_prime_of_dvd hp h, eq]
        next h => rw [← Nat.totient_mul_of_prime_of_not_dvd hp h, eq]
      · interval_cases j <;> rfl

  -- The two byte strings in W are witness indices, checked independently.
  let W := fun i : ℕ => ((0x100b271f0d0d1c170c0d0a1b020124052e1a0c120a0d08020101060403030717180d0e1a130d260910070c2a0a1302010d050c150a0c080a2205060704030811070201191b19062104032212060c040308020105050f07100905070f140c180a10080c0e0512080f09050704031504030403080e0a02010f0905020103070b06020103080403050b0f0d020102011e0d020106060201031b091102010101020103070e02010106040201060201010106020102010201040201000000000000 : ℕ) / 256^i % 256,
    (0x170f2b4726532224196724490815251b341b12131a2d0e0e02051e0904070d231c100f26141b3215150f24461c19080d121b12310e120e1b23080c09050709130b052c27221b1e230d0b27280c0e0a0a1308090e0711081b0f1b0b113a1e1f12180f11180a19101410061b1006170612070b0c16190508332306070413141b0c1c040614111f13101f1517100f2220111d0d0b0e0403121e141b070202060a04080f160502060f09030309080202050b070403040303050303000000000000 : ℕ) / 256^i % 256)
  let R := fun n k : ℕ => 0 < k ∧ k < n-2 ∧
    T k + T (n-k) / 2 ∈ ([3,5,9,11,20,36,41,54,98,105,114,135,189] : List ℕ)
  have witnesses : ∀ i : Fin 191, 5 < i.val →
      R i.val (W i.val).1 ∧ R i.val (W i.val).2 ∧ (W i.val).1 ≠ (W i.val).2 := by
    dsimp only [W,R,T]
    decide +kernel
  have exception : ∀ k : Fin 192, R 191 k.val ↔ k.val = 153 := by
    dsimp only [R,T]
    decide +kernel
  have tiny : ∀ i k : Fin 6, ¬ R i.val k.val := by
    dsimp only [R,T]
    decide +kernel
  classical
  let A := fun (n : ℕ) => (Ioo 0 (n-2)).filter (fun k => Good (k.totient + (n-k).totient/2))
  have mem (n k : ℕ) (hn : n ≤ 191) : k ∈ A n ↔ R n k := by
    dsimp only [A,R]
    rw [mem_filter, mem_Ioo, and_assoc]
    by_cases h : 0 < k ∧ k < n-2
    · have b1 := Nat.totient_le k
      have b2 := Nat.totient_le (n-k)
      rw [classify _ (by omega), trueT k (by omega), trueT (n-k) (by omega)]
    · tauto
  intro n hn hi
  change (5 < n → 0 < (A n).card) ∧ ((A n).card = 1 ↔ n = 191)
  by_cases he : n = 191
  · subst n
    have e : A 191 = {153} := by
      ext k
      rw [mem 191 k le_rfl, mem_singleton]
      by_cases hk : k < 192
      · exact exception ⟨k,hk⟩
      · dsimp only [R]; omega
    simp [e]
  by_cases h : 5 < n
  · obtain ⟨hx,hy,d⟩ := witnesses ⟨n, by omega⟩ h
    have hcard : 1 < (A n).card := one_lt_card.mpr
      ⟨_,(mem _ _ hi).mpr hx,_,(mem _ _ hi).mpr hy,d⟩
    omega
  · have e : A n = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro k hk
      have hh := (mem _ _ hi).mp hk
      have hk' := hh.2.1
      exact tiny ⟨n,by omega⟩ ⟨k,by omega⟩ hh
    simp [e, h, he]


/-- Only the first occurrences of 2 and 3 can cost a factor. -/
lemma totient_growth (n : ℕ) : n^6 ≤ 384 * n.totient^7 := by
  have aux (m : ℕ) :
      m^6 ≤ ((if 2 ∣ m then 64 else 1) * (if 3 ∣ m then 6 else 1)) * m.totient^7 := by
    induction m using induction_on_primes with
    | zero => simp
    | one => norm_num
    | prime_mul p a hp ih =>
      let w := fun j : ℕ => (if 2 ∣ j then 64 else 1 : ℕ) * (if 3 ∣ j then 6 else 1 : ℕ)
      have hw : w a ≤ w (p*a) := by
        apply Nat.mul_le_mul
        · split <;> split <;> first | omega | exact False.elim (by solve_by_elim [dvd_mul_of_dvd_right])
        · split <;> split <;> first | omega | exact False.elim (by solve_by_elim [dvd_mul_of_dvd_right])
      change a^6 ≤ w a * a.totient^7 at ih
      change (p*a)^6 ≤ w (p*a) * (p*a).totient^7
      rw [mul_pow]
      by_cases hd : p ∣ a
      · rw [Nat.totient_mul_of_prime_of_dvd hp hd, mul_pow, mul_left_comm (w (p*a))]
        exact Nat.mul_le_mul (Nat.pow_le_pow_right hp.pos (by decide)) (ih.trans (by gcongr))
      rw [Nat.totient_mul_of_prime_of_not_dvd hp hd, mul_pow]
      refine (Nat.mul_le_mul_left (p^6) ih).trans ?_
      rw [← mul_assoc (p^6) (w a), ← mul_assoc (w (p*a)) ((p-1)^7)]
      apply Nat.mul_le_mul_right
      by_cases low : p < 5
      · have := hp.two_le
        interval_cases p
        · simp [w, hd, Nat.prime_three.dvd_mul]
        · simp [w, hd, Nat.prime_two.dvd_mul]; split <;> decide
        · exact absurd hp (by decide)
      · have e : p^6 ≤ (p-1)^7 := by
          have f := Nat.pow_le_pow_left (show 4*p ≤ 5*(p-1) by omega) 6
          rw [mul_pow,mul_pow] at f
          have g := Nat.mul_le_mul_right ((p-1)^6) (show 4 ≤ p-1 by omega)
          rw [← pow_succ'] at g
          change 4 * (p-1)^6 ≤ (p-1)^7 at g
          omega
        rw [mul_comm (w (p*a))]
        exact Nat.mul_le_mul e hw
  exact (aux n).trans (Nat.mul_le_mul_right _ (by split <;> split <;> decide))

lemma localization {n k : ℕ} (hk : k ∈ Ioo 0 (n-2)) :
    let m := k.totient + (n-k).totient/2
    n^6 ≤ 559872 * m^7 ∧ m ≤ n := by
  obtain ⟨lo,hi⟩ := mem_Ioo.mp hk
  have he := Nat.totient_even (show 2 < n-k by omega)
  rw [even_iff_two_dvd] at he
  let m := k.totient + (n-k).totient/2
  refine ⟨?_, by have := Nat.totient_le k; have := Nat.totient_le (n-k); omega⟩
  by_cases h : n ≤ 3*k
  · calc
      _ ≤ (3*k)^6 := Nat.pow_le_pow_left h _
      _ ≤ 3^6 * (384 * k.totient^7) := by rw [mul_pow]; exact Nat.mul_le_mul_left _ (totient_growth k)
      _ ≤ 559872 * m^7 := by rw [← mul_assoc]; exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (Nat.le_add_right _ _) _)
  · have e := Nat.pow_le_pow_left (show 2*n ≤ 3*(n-k) by omega) 6
    have g := totient_growth (n-k)
    have j := Nat.pow_le_pow_left (show (n-k).totient ≤ 2*m by dsimp [m]; omega) 7
    rw [mul_pow, mul_pow] at e
    rw [mul_pow] at j
    change _ ≤ 559872 * m^7
    omega

/-- A necessary condition for positivity, without asking for a second index. -/
theorem coverage (h : ∀ n : ℕ, 5 < n → 0 < a n) (n : ℕ) (hn : 5 < n) :
    ∃ m ≤ n, Good m ∧ n^6 ≤ 559872 * m^7 := by
  classical
  obtain ⟨k,hk⟩ := card_pos.mp (h n hn)
  obtain ⟨r,g⟩ := mem_filter.mp hk
  exact ⟨_,(localization r).2,g,(localization r).1⟩


theorem main : H1 → H2 → type_of% @OMA.S_oeis_a235728_c2.main := by
  classical
  intro h₁ h₂
  have many (n : ℕ) (hn : 191 < n) : 1 < a n := by
    obtain ⟨u,v,huv,gu,gv,⟨k,hk,rfl⟩,⟨l,hl,rfl⟩⟩ := h₂ n hn
    unfold a
    exact one_lt_card.mpr ⟨k, mem_filter.mpr ⟨hk,gu⟩, l, mem_filter.mpr ⟨hl,gv⟩,
      fun eq => huv (by rw [eq])⟩
  constructor
  · intro n hn
    by_cases h : n ≤ 191
    · exact (h₁ n (by omega) h).1 hn
    · exact Nat.zero_lt_of_lt (many n (by omega))
  · intro n hn
    by_cases h : n ≤ 191
    · exact (h₁ n hn h).2
    · have := many n (by omega)
      omega

end OMA.R_oeis_a235728_c2_R1

