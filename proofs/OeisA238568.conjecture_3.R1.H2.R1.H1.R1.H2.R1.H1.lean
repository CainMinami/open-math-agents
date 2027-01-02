import OMAReductions.R_OeisA238568_conjecture_3_R1_H2_R1_H1_R1_H2_R1

/- Prime-chain bound for 4275 < x ≤ 8550. -/

namespace OeisA238568Upper

open Finset Nat

private def primes93 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89]

private def isPrime8649 (m : ℕ) : Bool :=
  93 ≤ m && m < 8649 && primes93.all (fun p => m % p != 0)

set_option maxHeartbeats 0 in
private lemma prime_mem_primes93 (p : ℕ) (hp : p.Prime) (hlt : p < 93) : p ∈ primes93 := by
  have hge : 2 ≤ p := hp.two_le
  interval_cases p <;> first | (exfalso; exact absurd hp (by decide)) | decide

private lemma isPrime8649_prime (m : ℕ) (h : isPrime8649 m = true) : m.Prime := by
  unfold isPrime8649 at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, bne_iff_ne, ne_eq] at h
  rcases h with ⟨⟨hm93, hm8649⟩, hndiv⟩
  by_contra hnp
  have hsq := Nat.minFac_sq_le_self (by omega) hnp
  have hp : (Nat.minFac m).Prime := Nat.minFac_prime (by omega)
  have hdvd : Nat.minFac m ∣ m := Nat.minFac_dvd m
  have hlt : Nat.minFac m < 93 := by nlinarith
  have hmem := prime_mem_primes93 (Nat.minFac m) hp hlt
  exact hndiv (Nat.minFac m) hmem (Nat.mod_eq_zero_of_dvd hdvd)

private def chain1 : List ℕ := [
  4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4397, 4409, 4421, 4423,
  4441, 4447
]

private def chain2 : List ℕ := [
  4447, 4451, 4457, 4463, 4481, 4483, 4493, 4507, 4513, 4517, 4519, 4523, 4547, 4549, 4561, 4567,
  4583, 4591, 4597, 4603, 4621, 4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4691, 4703,
  4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831, 4861,
  4871, 4877, 4889, 4903, 4909, 4919, 4931, 4933, 4937, 4943, 4951, 4957, 4967, 4969, 4973, 4987,
  4993, 4999, 5003, 5009, 5011, 5021, 5023, 5039, 5051, 5059, 5077, 5081, 5087, 5099, 5101, 5107,
  5113, 5119, 5147, 5153
]

private def chain3 : List ℕ := [
  5147, 5153, 5167, 5171, 5179, 5189, 5197, 5209, 5227, 5231, 5233, 5237, 5261, 5273, 5279, 5281,
  5297, 5303, 5309, 5323, 5333, 5347, 5351, 5381, 5387, 5393, 5399, 5407, 5413, 5417, 5419, 5431,
  5437, 5441, 5443, 5449, 5471, 5477, 5479, 5483, 5501, 5503, 5507, 5519, 5521, 5527, 5531, 5557,
  5563, 5569, 5573, 5581, 5591, 5623, 5639, 5641, 5647, 5651, 5653, 5657, 5659, 5669, 5683, 5689,
  5693, 5701, 5711, 5717, 5737, 5741, 5743, 5749, 5779, 5783, 5791, 5801, 5807, 5813, 5821, 5827,
  5839, 5843, 5849, 5851, 5857, 5861, 5867, 5869, 5879, 5881, 5897, 5903, 5923, 5927, 5939, 5953,
  5981, 5987, 6007, 6011, 6029, 6037, 6043, 6047, 6053, 6067, 6073, 6079, 6089, 6091, 6101, 6113,
  6121, 6131, 6133, 6143, 6151, 6163, 6173, 6197
]

private def chain4 : List ℕ := [
  6173, 6197, 6199, 6203, 6211, 6217, 6221, 6229, 6247, 6257, 6263, 6269, 6271, 6277, 6287, 6299,
  6301, 6311, 6317, 6323, 6329, 6337, 6343, 6353, 6359, 6361, 6367, 6373, 6379, 6389, 6397, 6421,
  6427, 6449, 6451, 6469, 6473, 6481, 6491, 6521, 6529, 6547, 6551, 6553, 6563, 6569, 6571, 6577,
  6581, 6599, 6607, 6619, 6637, 6653, 6659, 6661, 6673, 6679, 6689, 6691, 6701, 6703, 6709, 6719,
  6733, 6737, 6761, 6763, 6779, 6781, 6791, 6793, 6803, 6823, 6827, 6829, 6833, 6841, 6857, 6863,
  6869, 6871, 6883, 6899, 6907, 6911, 6917, 6947, 6949, 6959, 6961, 6967, 6971, 6977, 6983, 6991,
  6997, 7001, 7013, 7019, 7027, 7039, 7043, 7057, 7069, 7079, 7103, 7109, 7121, 7127, 7129, 7151,
  7159, 7177, 7187, 7193, 7207, 7211, 7213, 7219, 7229, 7237, 7243, 7247, 7253, 7283, 7297, 7307,
  7309, 7321, 7331, 7333, 7349, 7351, 7369, 7393, 7411, 7417
]

private def chain5 : List ℕ := [
  7417, 7433, 7451, 7457, 7459, 7477, 7481, 7487, 7489, 7499, 7507, 7517, 7523, 7529, 7537, 7541,
  7547, 7549, 7559, 7561, 7573, 7577, 7583, 7589, 7591, 7603, 7607, 7621, 7639, 7643, 7649, 7669,
  7673, 7681, 7687, 7691, 7699, 7703, 7717, 7723, 7727, 7741, 7753, 7757, 7759, 7789, 7793, 7817,
  7823, 7829, 7841, 7853, 7867, 7873, 7877, 7879, 7883, 7901, 7907, 7919, 7927, 7933, 7937, 7949,
  7951, 7963, 7993, 8009, 8011, 8017, 8039, 8053, 8059, 8069, 8081, 8087, 8089, 8093, 8101, 8111,
  8117, 8123, 8147, 8161, 8167, 8171, 8179, 8191, 8209, 8219, 8221, 8231, 8233, 8237, 8243, 8263,
  8269, 8273, 8287, 8291, 8293, 8297, 8311, 8317, 8329, 8353, 8363, 8369, 8377, 8387, 8389, 8419,
  8423, 8429, 8431, 8443, 8447, 8461, 8467, 8501, 8513, 8521, 8527, 8537, 8539, 8543, 8563
]


private def checkChain (gap finish : ℕ) : ℕ → List ℕ → Bool
  | prev, [] => finish < prev
  | prev, q :: rest =>
      prev < q && q ≤ prev + gap && isPrime8649 q && checkChain gap finish q rest

set_option maxHeartbeats 0 in
private lemma check1 : checkChain 30 4446 4273 chain1.tail = true := by decide

set_option maxHeartbeats 0 in
private lemma check2 : checkChain 30 5150 4447 chain2.tail = true := by decide

set_option maxHeartbeats 0 in
private lemma check3 : checkChain 32 6180 5147 chain3.tail = true := by decide

set_option maxHeartbeats 0 in
private lemma check4 : checkChain 30 7416 6173 chain4.tail = true := by decide

set_option maxHeartbeats 0 in
private lemma check5 : checkChain 34 8550 7417 chain5.tail = true := by decide

private lemma exists_in_chain (gap finish prev : ℕ) (L : List ℕ) (x : ℕ)
    (hchk : checkChain gap finish prev L = true) (hlo : prev ≤ x) (hhi : x ≤ finish) :
    ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + gap := by
  induction L generalizing prev with
  | nil =>
    simp only [checkChain, decide_eq_true_eq] at hchk
    omega
  | cons q rest ih =>
    simp only [checkChain, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨hlt, hgap⟩, hpr⟩, hrest⟩
    by_cases hx : x < q
    · exact ⟨q, isPrime8649_prime q hpr, hx, by omega⟩
    · exact ih q hrest (by omega)

private lemma log_4446_lt : Real.log (4446 : ℝ) < 8.4 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have he1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hpow : (2.7182818283 : ℝ) ^ 8 < (Real.exp 1) ^ 8 := by gcongr
  have hsplit : Real.exp (8.4 : ℝ) = (Real.exp 1) ^ 8 * Real.exp (0.4 : ℝ) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
  have hseries : 36712873 / 24609375 ≤ Real.exp (0.4 : ℝ) := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ (0.4 : ℝ)) 8
    have hsum :
        (∑ i ∈ Finset.range 8, (0.4 : ℝ) ^ i / i !) = 36712873 / 24609375 := by
      norm_num
    rwa [hsum] at h
  rw [hsplit]
  have hnum : (4446 : ℝ) < (2.7182818283 : ℝ) ^ 8 * (36712873 / 24609375) := by norm_num
  have hpos : (0 : ℝ) < 36712873 / 24609375 := by norm_num
  nlinarith

private lemma log_5150_lt : Real.log (5150 : ℝ) < 8.6 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have he1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have he2 : (1.2 : ℝ) ≤ Real.exp (0.2 : ℝ) := by
    have := Real.add_one_le_exp (0.2 : ℝ); linarith
  have hpow : (2.7182818283 : ℝ) ^ 8 < (Real.exp 1) ^ 8 := by gcongr
  have hpow2 : (1.2 : ℝ) ^ 3 ≤ (Real.exp (0.2 : ℝ)) ^ 3 := by gcongr
  have hsplit : Real.exp (8.6 : ℝ) = (Real.exp 1) ^ 8 * (Real.exp (0.2 : ℝ)) ^ 3 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]; norm_num
  rw [hsplit]
  have hnum : (5150 : ℝ) < (2.7182818283 : ℝ) ^ 8 * (1.2 : ℝ) ^ 3 := by norm_num
  have hpos : (0 : ℝ) < (Real.exp 1) ^ 8 := by positivity
  nlinarith

private lemma log_6180_lt : Real.log (6180 : ℝ) < 8.8 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have he1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have he2 : (1.2 : ℝ) ≤ Real.exp (0.2 : ℝ) := by
    have := Real.add_one_le_exp (0.2 : ℝ); linarith
  have hpow : (2.7182818283 : ℝ) ^ 8 < (Real.exp 1) ^ 8 := by gcongr
  have hpow2 : (1.2 : ℝ) ^ 4 ≤ (Real.exp (0.2 : ℝ)) ^ 4 := by gcongr
  have hsplit : Real.exp (8.8 : ℝ) = (Real.exp 1) ^ 8 * (Real.exp (0.2 : ℝ)) ^ 4 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]; norm_num
  rw [hsplit]
  have hnum : (6180 : ℝ) < (2.7182818283 : ℝ) ^ 8 * (1.2 : ℝ) ^ 4 := by norm_num
  have hpos : (0 : ℝ) < (Real.exp 1) ^ 8 := by positivity
  nlinarith

private lemma log_7416_lt : Real.log (7416 : ℝ) < 9 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have he1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have he2 : (1.2 : ℝ) ≤ Real.exp (0.2 : ℝ) := by
    have := Real.add_one_le_exp (0.2 : ℝ); linarith
  have hpow : (2.7182818283 : ℝ) ^ 8 < (Real.exp 1) ^ 8 := by gcongr
  have hpow2 : (1.2 : ℝ) ^ 5 ≤ (Real.exp (0.2 : ℝ)) ^ 5 := by gcongr
  have hsplit : Real.exp (9 : ℝ) = (Real.exp 1) ^ 8 * (Real.exp (0.2 : ℝ)) ^ 5 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]; norm_num
  rw [hsplit]
  have hnum : (7416 : ℝ) < (2.7182818283 : ℝ) ^ 8 * (1.2 : ℝ) ^ 5 := by norm_num
  have hpos : (0 : ℝ) < (Real.exp 1) ^ 8 := by positivity
  nlinarith

private lemma log_8550_lt : Real.log (8550 : ℝ) < 9.2 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have he1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have he2 : (1.2 : ℝ) ≤ Real.exp (0.2 : ℝ) := by
    have := Real.add_one_le_exp (0.2 : ℝ); linarith
  have hpow : (2.7182818283 : ℝ) ^ 9 < (Real.exp 1) ^ 9 := by gcongr
  have hsplit : Real.exp (9.2 : ℝ) = (Real.exp 1) ^ 9 * Real.exp (0.2 : ℝ) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
  rw [hsplit]
  have hnum : (8550 : ℝ) < (2.7182818283 : ℝ) ^ 9 * (1.2 : ℝ) := by norm_num
  have hpos : (0 : ℝ) < (Real.exp 1) ^ 9 := by positivity
  nlinarith

private lemma close_with_gap (x q G x0 : ℕ) (U : ℝ)
    (hqp : q.Prime) (hxq : x < q) (hgap : q ≤ x + G)
    (hx1 : 1 < x) (hx0 : x0 ≤ x) (hlog : Real.log (x : ℝ) < U)
    (hnum : (G : ℝ) < (x0 : ℝ) / (2 * U ^ 2)) :
    ∃ q : ℕ, q.Prime ∧ x < q ∧
      (q : ℝ) ≤ (x : ℝ) * (1 + 1 / (2 * Real.log (x : ℝ) ^ 2)) := by
  refine ⟨q, hqp, hxq, ?_⟩
  have hq_le : (q : ℝ) ≤ (x : ℝ) + G := by exact_mod_cast hgap
  have hrhs : (x : ℝ) * (1 + 1 / (2 * Real.log (x : ℝ) ^ 2)) =
      (x : ℝ) + (x : ℝ) / (2 * Real.log (x : ℝ) ^ 2) := by ring
  rw [hrhs]
  have hx_gt1 : (1 : ℝ) < x := by exact_mod_cast hx1
  have hx_pos : (0 : ℝ) < x := by linarith
  have hlog_pos : 0 < Real.log (x : ℝ) := Real.log_pos hx_gt1
  have hden_pos : 0 < 2 * Real.log (x : ℝ) ^ 2 := by positivity
  have hden_lt : 2 * Real.log (x : ℝ) ^ 2 < 2 * U ^ 2 := by nlinarith
  have hdiv : (x : ℝ) / (2 * U ^ 2) < (x : ℝ) / (2 * Real.log (x : ℝ) ^ 2) :=
    div_lt_div_of_pos_left hx_pos hden_pos hden_lt
  have hx0_le : (x0 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx0
  have hmono : (x0 : ℝ) / (2 * U ^ 2) ≤ (x : ℝ) / (2 * U ^ 2) :=
    div_le_div_of_nonneg_right hx0_le (by positivity)
  linarith

end OeisA238568Upper

open OeisA238568Upper in
theorem OMA.solution : OMA.R_OeisA238568_conjecture_3_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro x hlo hhi
  by_cases h1 : x ≤ 4446
  · obtain ⟨q, hqp, hxq, hgap⟩ :=
      exists_in_chain 30 4446 4273 chain1.tail x check1 (by omega) h1
    have hlog : Real.log (x : ℝ) < 8.4 :=
      lt_of_le_of_lt (Real.log_le_log (by exact_mod_cast (show 0 < x by omega))
        (by exact_mod_cast h1)) log_4446_lt
    exact close_with_gap x q 30 4276 8.4 hqp hxq hgap (by omega) (by omega) hlog (by norm_num)
  · by_cases h2 : x ≤ 5150
    · obtain ⟨q, hqp, hxq, hgap⟩ :=
        exists_in_chain 30 5150 4447 chain2.tail x check2 (by omega) h2
      have hlog : Real.log (x : ℝ) < 8.6 :=
        lt_of_le_of_lt (Real.log_le_log (by exact_mod_cast (show 0 < x by omega))
          (by exact_mod_cast h2)) log_5150_lt
      exact close_with_gap x q 30 4447 8.6 hqp hxq hgap (by omega) (by omega) hlog (by norm_num)
    · by_cases h3 : x ≤ 6180
      · obtain ⟨q, hqp, hxq, hgap⟩ :=
          exists_in_chain 32 6180 5147 chain3.tail x check3 (by omega) h3
        have hlog : Real.log (x : ℝ) < 8.8 :=
          lt_of_le_of_lt (Real.log_le_log (by exact_mod_cast (show 0 < x by omega))
            (by exact_mod_cast h3)) log_6180_lt
        exact close_with_gap x q 32 5151 8.8 hqp hxq hgap (by omega) (by omega) hlog (by norm_num)
      · by_cases h4 : x ≤ 7416
        · obtain ⟨q, hqp, hxq, hgap⟩ :=
            exists_in_chain 30 7416 6173 chain4.tail x check4 (by omega) h4
          have hlog : Real.log (x : ℝ) < 9 :=
            lt_of_le_of_lt (Real.log_le_log (by exact_mod_cast (show 0 < x by omega))
              (by exact_mod_cast h4)) log_7416_lt
          exact close_with_gap x q 30 6181 9 hqp hxq hgap (by omega) (by omega) hlog (by norm_num)
        · obtain ⟨q, hqp, hxq, hgap⟩ :=
            exists_in_chain 34 8550 7417 chain5.tail x check5 (by omega) (by omega)
          have hlog : Real.log (x : ℝ) < 9.2 :=
            lt_of_le_of_lt (Real.log_le_log (by exact_mod_cast (show 0 < x by omega))
              (by exact_mod_cast hhi)) log_8550_lt
          exact close_with_gap x q 34 7417 9.2 hqp hxq hgap (by omega) (by omega) hlog (by norm_num)
