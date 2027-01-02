import OMAReductions.R_Erdos11_erdos_11_variants_all_odd_R3_H1_R1
import Mathlib

/-! Sub-split of `Erdos11.erdos_11.variants.all_odd.R3.H1.R1.H2`: explicit witnesses for `251 < n ≤ 551`, open tail above. -/

namespace OMA.R_Erdos11_erdos_11_variants_all_odd_R3_H1_R1_H2_R1

private theorem block_252 (n : ℕ) (hlo : 252 ≤ n) (hhi : n ≤ 276) :
    Odd n → n < 2 ^ 50 → ∃ k l : ℕ, Squarefree k ∧ n = k + 2 ^ l := by
  interval_cases n
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨251, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨254, 0, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨255, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨258, 0, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨259, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨262, 0, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨263, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨266, 0, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨267, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨269, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨271, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨274, 0, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)

private theorem block_277 (n : ℕ) (hlo : 277 ≤ n) (hhi : n ≤ 301) :
    Odd n → n < 2 ^ 50 → ∃ k l : ℕ, Squarefree k ∧ n = k + 2 ^ l := by
  interval_cases n
  · intro h0 h1; exact ⟨273, 2, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨278, 0, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨277, 2, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨282, 0, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨283, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨286, 0, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨287, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨290, 0, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨291, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨293, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨295, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨298, 0, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨299, 1, (by decide +kernel), (by norm_num)⟩

private theorem block_302 (n : ℕ) (hlo : 302 ≤ n) (hhi : n ≤ 326) :
    Odd n → n < 2 ^ 50 → ∃ k l : ℕ, Squarefree k ∧ n = k + 2 ^ l := by
  interval_cases n
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨302, 0, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨303, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨305, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨307, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨310, 0, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨311, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨314, 0, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨313, 2, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨318, 0, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨319, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨322, 0, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨323, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)

private theorem block_327 (n : ℕ) (hlo : 327 ≤ n) (hhi : n ≤ 351) :
    Odd n → n < 2 ^ 50 → ∃ k l : ℕ, Squarefree k ∧ n = k + 2 ^ l := by
  interval_cases n
  · intro h0 h1; exact ⟨326, 0, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨327, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨330, 0, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨331, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨334, 0, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨335, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨337, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨339, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨341, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨341, 2, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨346, 0, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨347, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨349, 1, (by decide +kernel), (by norm_num)⟩

private theorem block_352 (n : ℕ) (hlo : 352 ≤ n) (hhi : n ≤ 376) :
    Odd n → n < 2 ^ 50 → ∃ k l : ℕ, Squarefree k ∧ n = k + 2 ^ l := by
  interval_cases n
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨349, 2, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨354, 0, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨355, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨358, 0, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨359, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨362, 0, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨357, 3, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨366, 0, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨367, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨370, 0, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨371, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨374, 0, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)

private theorem block_377 (n : ℕ) (hlo : 377 ≤ n) (hhi : n ≤ 401) :
    Odd n → n < 2 ^ 50 → ∃ k l : ℕ, Squarefree k ∧ n = k + 2 ^ l := by
  interval_cases n
  · intro h0 h1; exact ⟨373, 2, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨377, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨379, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨382, 0, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨383, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨386, 0, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨385, 2, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨390, 0, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨391, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨394, 0, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨395, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨398, 0, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨399, 1, (by decide +kernel), (by norm_num)⟩

private theorem block_402 (n : ℕ) (hlo : 402 ≤ n) (hhi : n ≤ 426) :
    Odd n → n < 2 ^ 50 → ∃ k l : ℕ, Squarefree k ∧ n = k + 2 ^ l := by
  interval_cases n
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨402, 0, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨403, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨406, 0, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨407, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨410, 0, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨411, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨413, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨415, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨418, 0, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨419, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨422, 0, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨421, 2, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)

private theorem block_427 (n : ℕ) (hlo : 427 ≤ n) (hhi : n ≤ 451) :
    Odd n → n < 2 ^ 50 → ∃ k l : ℕ, Squarefree k ∧ n = k + 2 ^ l := by
  interval_cases n
  · intro h0 h1; exact ⟨426, 0, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨427, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨430, 0, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨431, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨434, 0, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨435, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨438, 0, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨439, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨442, 0, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨443, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨446, 0, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨447, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨449, 1, (by decide +kernel), (by norm_num)⟩

private theorem block_452 (n : ℕ) (hlo : 452 ≤ n) (hhi : n ≤ 476) :
    Odd n → n < 2 ^ 50 → ∃ k l : ℕ, Squarefree k ∧ n = k + 2 ^ l := by
  interval_cases n
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨451, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨454, 0, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨455, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨458, 0, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨457, 2, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨462, 0, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨463, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨466, 0, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨467, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨470, 0, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨471, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨474, 0, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)

private theorem block_477 (n : ℕ) (hlo : 477 ≤ n) (hhi : n ≤ 501) :
    Odd n → n < 2 ^ 50 → ∃ k l : ℕ, Squarefree k ∧ n = k + 2 ^ l := by
  interval_cases n
  · intro h0 h1; exact ⟨473, 2, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨478, 0, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨479, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨482, 0, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨483, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨485, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨487, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨489, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨491, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨494, 0, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨493, 2, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨498, 0, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨499, 1, (by decide +kernel), (by norm_num)⟩

private theorem block_502 (n : ℕ) (hlo : 502 ≤ n) (hhi : n ≤ 526) :
    Odd n → n < 2 ^ 50 → ∃ k l : ℕ, Squarefree k ∧ n = k + 2 ^ l := by
  interval_cases n
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨502, 0, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨503, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨506, 0, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨505, 2, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨510, 0, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨511, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨514, 0, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨515, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨518, 0, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨519, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨521, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨523, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)

private theorem block_527 (n : ℕ) (hlo : 527 ≤ n) (hhi : n ≤ 551) :
    Odd n → n < 2 ^ 50 → ∃ k l : ℕ, Squarefree k ∧ n = k + 2 ^ l := by
  interval_cases n
  · intro h0 h1; exact ⟨526, 0, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨527, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨530, 0, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨517, 4, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨534, 0, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨535, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨538, 0, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨537, 2, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨542, 0, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨543, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨546, 0, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨547, 1, (by decide +kernel), (by norm_num)⟩
  · intro h0 h1; exact absurd h0 (by decide)
  · intro h0 h1; exact ⟨547, 2, (by decide +kernel), (by norm_num)⟩

def H1 : Prop := ∀ n : ℕ, 251 < n → n ≤ 551 → Odd n → n < 2 ^ 50 → ∃ k l : ℕ, Squarefree k ∧ n = k + 2 ^ l

def H2 : Prop := ∀ n : ℕ, 551 < n → Odd n → n < 2 ^ 50 → ∃ k l : ℕ, Squarefree k ∧ n = k + 2 ^ l

theorem H1_holds : H1 := by
  intro n hlo hhi h0 h1
  rcases Nat.lt_or_ge n 277 with g276 | g276
  · exact block_252 n (by omega) (by omega) h0 h1
  rcases Nat.lt_or_ge n 302 with g301 | g301
  · exact block_277 n (by omega) (by omega) h0 h1
  rcases Nat.lt_or_ge n 327 with g326 | g326
  · exact block_302 n (by omega) (by omega) h0 h1
  rcases Nat.lt_or_ge n 352 with g351 | g351
  · exact block_327 n (by omega) (by omega) h0 h1
  rcases Nat.lt_or_ge n 377 with g376 | g376
  · exact block_352 n (by omega) (by omega) h0 h1
  rcases Nat.lt_or_ge n 402 with g401 | g401
  · exact block_377 n (by omega) (by omega) h0 h1
  rcases Nat.lt_or_ge n 427 with g426 | g426
  · exact block_402 n (by omega) (by omega) h0 h1
  rcases Nat.lt_or_ge n 452 with g451 | g451
  · exact block_427 n (by omega) (by omega) h0 h1
  rcases Nat.lt_or_ge n 477 with g476 | g476
  · exact block_452 n (by omega) (by omega) h0 h1
  rcases Nat.lt_or_ge n 502 with g501 | g501
  · exact block_477 n (by omega) (by omega) h0 h1
  rcases Nat.lt_or_ge n 527 with g526 | g526
  · exact block_502 n (by omega) (by omega) h0 h1
  exact block_527 n (by omega) (by omega) h0 h1

theorem main : H1 → H2 → OMA.R_Erdos11_erdos_11_variants_all_odd_R3_H1_R1.H2 := by
  intro hA hB n hlb h0 h1
  by_cases hle : n ≤ 551
  · exact hA n hlb hle h0 h1
  · exact hB n (by omega) h0 h1

end OMA.R_Erdos11_erdos_11_variants_all_odd_R3_H1_R1_H2_R1
