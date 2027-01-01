import OMAReductions.R_oeis_a237595_R1_H3_R1_H2_R1_H2_R1

-- Step oeis-a237595.R1.H3.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a237595.R1.H3.R1.H2.R1.H2.R1
-- Credit: @huurou
-- H1 := ∀ n : ℕ, 602 < n → n ≤ 1204 → ∃ k, 0 < k ∧ 2 * k ≤ n + 1 ∧     (Nat.primeCounting (n + k * (k + 1) / 2)).Prime

-- Credit: @AmbiguousBazooka
-- Source: https://lefttosolve.com/r/178274#proofs/oeis-a237595.R1.H3.R1.H2.R1.H1.lean
-- Source: https://oeis.org/A237595
-- 先行区間の検証法を使い、603から1204までの602個の証人を新たに求めた。
-- π(m)はm=0から9ビットずつ、kはn=603から8ビットずつ格納する。
-- 素数計数の漸化式を1206まで検証してから、各kを用いた命題を判定する。

namespace A237595To1204

private def piPacked : ℕ :=
  0x3158ac562b158ac46231188c46231188c361b0d86c361b0984c26130984c160b0582c160b0582c160b0180c06030180c0602fd7ebf5fafd7ebf5fafd7ebe5f2f57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abc5e2f178bc5e2ed76bb5daed76ba5d2e974ba5d2e974b95cae572b95cae170b85c2e170b75badd6eb65b2d56ab55aad168b45a2d168b45a2d168b45a2d168b45a2d168b359acd66b359ac964b158ac562b158ac562b158ac160af57abd5eaf57abd5eaf57ab95cae572b95cad56ab158ac562b158ac562b158ab55aa954aa552a954a954aa552a8542a150a8542a150a8542a150a753a9d4ea753a994ca6532994ca6532954aa552a954aa45229148a45228d46a351a8944a25128944a25128944a25128944a150a8542a150a8140a050281409f4fa7d3e9e4f2793c9e4f2793c9d4ea753a9d4ea753a9d4ea71389c4e271389c4e26d369b4da69349a4d269349a4d269349a4d269349a4d269349a4d26532994ca6130974ba5d2e964b2592c964b2592c964b2592c964b2552a954aa51289349a4d269249249249249249249249249249249245229148a45229148a4522904823d1e8f47a391c8d46a351a8d46a351a8d46a31188b45a2d168b45a2d168b45a2d168a45229148a45229148a45225128944a25128944a25128944a25128844221108743a1d0e8743a1d0e86432190c8542a150a8542a1108844221108844220d068341a09048241209048140a05028140a010080402010080401fcfe7f3f9fcfe7f3f9fcfe7e3f1f8fc7e3f1f8fc7d3e9f4fa7d3e9f4fa7d3e9f0f87c3e1f0f87c3e1ecf67b3d9ecf67a3d1e8f4793c9e4f2793c9e4f2793c9e4f2783c1dcee773b9dcee763b1d8ec763b1d4ea753a9d0e873399cce673399cce673399c8e472391c8e472391c8e472391c4e270381c0e06f379bcde6f379b8dc6e371b8dc6d369b0d86c361b0d86b359acd66b359a8d46a351a8d46a351a8d469349a4d269349a0d0673399cce6733998cc6633198cc6532994ca6532994ca6532990c86432190c8633198cc6633198cc6633198cc6633198cc66331988c46130984c26130984c26130984c26030180c0603017cbe5f2f978bc5e2f178bc5e2f174ba5d2e970b85c2e170b85c2e16cb65b2d96cb65b2d96cb65b2d968b45a2d164b2582c160b0572b95cae572b95cae562b158ac562b154aa552a950a8542a150a85329948a45229148a45229148a45128940a05028140a05028140a04f2793c9e4f2793c9e4e271389c4d269349a4d269349a4c26130984c2612c964b25928944a2512894492492492492492090482412090482411c8e472391c8e46231188c452291088442211088442211088432190c8643219088442211088442211088442211088441209048240200fc7e3f1f8f87c3e1f0f87c3e1f0f87c3e1f0f87c3d1e8f47a3d1e8f47a3d1e8f0783b1d8ec763a1d0e8743a1d0e472381c0e070381c0dc6e371b8dc6e361b0d86c361b0d46a351a8d46a351a8d46a341a0cc6633198cc6632190c86431188c06030180bc5e2f178bc5e2f178bc5e2f178b85c2e170b85c2e170b85c2e170b45a2c160b0582b158a8542a150a8542a150a85429148a05028140a050271389c4e27138984c26130944a25128944a241209048241208c46221108844221108844221108442201008040201007c3e1f0f8783c1e0f0783c1e0f0783c1e0f0783c1d0e8743a1c0e06c361b0d86834190c86432180c06030180c06030170b85c2e170b8582c160b0542a150a8542a140a04c261309848241209048241108840201008040200f0783c1e0f078381c0e070341a0c06030180b0582c160b0582814090482412090482010080401c0e06030180c050281008040200c0602010040000

private def ksPacked : ℕ :=
  0x10101010102020303030404040405050505050606060606060101010101010101010102020303030404040101010101010101010102020303030404040405050505050606060606060707070707070708080808080808080909090909090909090a0a0a0a0a0a0a0a0a0a0c0b0b0b0b0b0b0b010101010202030303040404040c050505050d0d060601010101010102020303030404040405050505050606060606060f0707070707070a0a08010102020803030b090404090909050513130a0a06060a0a11111107070b0b0b0b0b0b0801010101010102020303030404040405050505050606060606060101010102020303030404040408050505050909060606060f0f0f070707070a0a0a11080808080b0b0b010101010101010101010202030303040404040505050505060606060606070707070707070808080808080808090909010101010202030303040404040a05050505010101010202030303040404040c050505050808060606060d0d09070707070d0d0d1a080808080a0e0e0e0e090909090b0b0b161a0f0101010101010101010101010202030303040404040501010101010101010101010101010202030303040404040505050505060606060606070707070707070808080101010102020303030404040409050505050a0a060606060101010101010101010102020303030404040405050505050606060606060707070707070708080808080808080909090909090909090a0a0a0a0a0a0a0a0a0a0f0b0b0b0b0b0b0b0b0b0b10100c0c0c0c0c0c0c0c0c0c1111110d0d0d0d0d0d0d0d0d0d010102020e03030e0e04040e0e0e05

private def piAt (m : ℕ) : ℕ := (piPacked >>> (9 * m)) &&& 511

private def kAt (i : ℕ) : ℕ := (ksPacked >>> (8 * i)) &&& 255

private def allRange (P : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, lo => P lo
  | d + 1, lo => allRange P d lo && allRange P d (lo + (1 <<< d))

private theorem allRange_spec (P : ℕ → Bool) :
    ∀ d lo k, lo ≤ k → k < lo + 2 ^ d → allRange P d lo = true → P k = true
  | 0, lo, k, h1, h2, h => by
    have : k = lo := by omega
    subst this; exact h
  | d + 1, lo, k, h1, h2, h => by
    simp only [allRange, Bool.and_eq_true, Nat.shiftLeft_eq, one_mul] at h
    by_cases hk : k < lo + 2 ^ d
    · exact allRange_spec P d lo k h1 hk h.1
    · exact allRange_spec P d (lo + 2 ^ d) k (by omega) (by rw [pow_succ'] at h2; omega) h.2

-- 35以上1206以下の合成数には必ず34以下の素因数がある。
-- 素数計数の各段で大きな素数判定を展開せず、34!と互いに素かを調べる。
private def smallPrime (p : ℕ) : Bool :=
  if p ≤ 34 then decide p.Prime else decide (p.gcd (Nat.factorial 34) = 1)

private theorem smallPrime_iff {p : ℕ} (hp : p ≤ 1206) :
    smallPrime p = true ↔ p.Prime := by
  unfold smallPrime
  split
  · simp only [decide_eq_true_eq]
  · rename_i h
    simp only [decide_eq_true_eq]
    change p.Coprime (Nat.factorial 34) ↔ p.Prime
    constructor
    · intro hcop
      by_contra hn
      have hmin : 35 ≤ p.minFac :=
        (Nat.coprime_factorial_iff (m := p) (n := 34) (by omega)).mp hcop
      have hbig : 35 ^ 2 ≤ p :=
        (Nat.pow_le_pow_left hmin 2).trans (Nat.minFac_sq_le_self (by omega) hn)
      omega
    · exact fun hpr => hpr.coprime_factorial_of_lt (by omega)

private def piStepCheck (m : ℕ) : Bool :=
  if m < 1206 then
    decide (piAt (m + 1) = piAt m + if smallPrime (m + 1) then 1 else 0)
  else true

set_option maxHeartbeats 2000000 in
private theorem piStepCheck_ok : allRange piStepCheck 11 0 = true := by
  decide +kernel

private theorem primeCounting_eq_piAt :
    ∀ m : ℕ, m ≤ 1206 → Nat.primeCounting m = piAt m := by
  intro m
  induction m with
  | zero =>
    intro _
    decide
  | succ m ih =>
    intro hm
    have hprev := ih (by omega)
    have hstep := allRange_spec piStepCheck 11 0 m (by omega) (by omega) piStepCheck_ok
    simp only [piStepCheck, show m < 1206 by omega, ↓reduceIte, decide_eq_true_eq] at hstep
    simp only [smallPrime_iff hm] at hstep
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_succ]
    change Nat.primeCounting m + (if (m + 1).Prime then 1 else 0) = _
    rw [hprev, hstep]

private def kCheck (i : ℕ) : Bool :=
  if i < 602 then
    let n := 603 + i
    let k := kAt i
    let arg := n + k * (k + 1) / 2
    decide (0 < k ∧ 2 * k ≤ n + 1 ∧ arg ≤ 1206 ∧ piAt arg ≤ 1206 ∧ smallPrime (piAt arg) = true)
  else true

set_option maxHeartbeats 2000000 in
private theorem kCheck_ok : allRange kCheck 10 0 = true := by
  decide +kernel

end A237595To1204

open A237595To1204 in
theorem OMA.solution : OMA.R_oeis_a237595_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi
  have hok := allRange_spec kCheck 10 0 (n - 603) (by omega) (by omega) kCheck_ok
  simp only [kCheck, show n - 603 < 602 by omega, ↓reduceIte, decide_eq_true_eq] at hok
  have hneq : 603 + (n - 603) = n := by omega
  rw [hneq] at hok
  obtain ⟨hkpos, hkle, hargle, hpile, hp⟩ := hok
  refine ⟨kAt (n - 603), hkpos, hkle, ?_⟩
  rw [primeCounting_eq_piAt _ hargle]
  exact (smallPrime_iff hpile).mp hp
