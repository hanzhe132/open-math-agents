import OMAReductions.R_oeis_a228947_R1_H3_R2
import ValuationGraph
import Mathlib

-- Reduction oeis-a228947.R1.H3.R2.H2.R2 of step oeis-a228947.R1.H3.R2.H2
-- Mod-5, mod-7, mod-11 and mod-13 forced-factor splits, plus golden-ratio
-- eliminations of omega=5 (primes >=11) and omega<=7 (primes >=17).

namespace OMA.R_oeis_a228947_R1_H3_R2_H2_R2

open ArithmeticFunction

/-- Imported weighted-graph vertex inequality, kept as a named dependency of the final
reduction so the valuation-graph module is part of this file's formal imports. -/
lemma weighted_demand_le_supply {m p : ℕ}
    (heq : sigma 1 (m ^ 2) = m ^ 2 + Nat.totient (m ^ 2))
    (hp : p ∈ m.primeFactors) :
    m.factorization p ≤ A228947.weightedInSum m p :=
  A228947.vertex_demand_le_supply_of_solution heq hp

lemma no_card5_ge_eleven {m : ℕ} (hm_pos : 0 < m)
    (hcard : m.primeFactors.card = 5)
    (hge : ∀ p ∈ m.primeFactors, 11 ≤ p)
    (heq : sigma 1 (m ^ 2) = m ^ 2 + Nat.totient (m ^ 2)) : False := by
  have hprod_ge : ((10 : ℚ) / 11) ^ 5 ≤
      ∏ p ∈ (m ^ 2).primeFactors, (1 - (p : ℚ)⁻¹) := by
    rw [Nat.primeFactors_pow m two_ne_zero]
    have hconst : ((10 : ℚ) / 11) ^ 5 = ∏ _p ∈ m.primeFactors, ((10 : ℚ) / 11) := by
      rw [Finset.prod_const, hcard]
    rw [hconst]
    refine Finset.prod_le_prod (fun _ _ => by norm_num) fun p hp => ?_
    have hp11 : (11 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hge p hp
    have hp_pos : (0 : ℚ) < p := by linarith
    rw [le_sub_iff_add_le, inv_eq_one_div]
    have : (1 : ℚ) / p ≤ 1 / 11 := one_div_le_one_div_of_le (by norm_num) hp11
    linarith
  have hphi_q : (100000 : ℚ) * (m ^ 2 : ℕ) ≤ 161051 * (Nat.totient (m ^ 2) : ℕ) := by
    have htot : (Nat.totient (m ^ 2) : ℚ) =
        (m ^ 2 : ℕ) * ∏ p ∈ (m ^ 2).primeFactors, (1 - (p : ℚ)⁻¹) :=
      Nat.totient_eq_mul_prod_factors (m ^ 2)
    have hA_nn : (0 : ℚ) ≤ (m ^ 2 : ℕ) := Nat.cast_nonneg _
    have hmul := mul_le_mul_of_nonneg_left hprod_ge hA_nn
    rw [← htot] at hmul
    norm_num at hmul ⊢
    linarith
  have hphi_nat : 100000 * m ^ 2 ≤ 161051 * Nat.totient (m ^ 2) := by
    exact_mod_cast hphi_q
  have hbound : (m ^ 2 + Nat.totient (m ^ 2)) * Nat.totient (m ^ 2) ≤ (m ^ 2) ^ 2 := by
    rw [← heq]
    exact OMA.R_oeis_a228947_R1_H3_R2.sigma_mul_totient_le_sq (m ^ 2)
  have h1q : (100000 : ℚ) * (m ^ 2 : ℕ) ≤ 161051 * (Nat.totient (m ^ 2) : ℚ) := by
    exact_mod_cast hphi_nat
  have h2q : ((m ^ 2 : ℕ) + (Nat.totient (m ^ 2) : ℚ)) * (Nat.totient (m ^ 2) : ℚ) ≤
      ((m ^ 2 : ℕ) : ℚ) ^ 2 := by
    exact_mod_cast hbound
  have hXpos : (0 : ℚ) < (m ^ 2 : ℕ) := by
    exact_mod_cast sq_pos_of_pos hm_pos
  nlinarith [h1q, h2q, hXpos]

lemma no_card_le7_ge_seventeen {m : ℕ} (hm_pos : 0 < m)
    (hcard : m.primeFactors.card ≤ 7)
    (hge : ∀ p ∈ m.primeFactors, 17 ≤ p)
    (heq : sigma 1 (m ^ 2) = m ^ 2 + Nat.totient (m ^ 2)) : False := by
  have hprod_ge_k : ((16 : ℚ) / 17) ^ m.primeFactors.card ≤
      ∏ p ∈ (m ^ 2).primeFactors, (1 - (p : ℚ)⁻¹) := by
    rw [Nat.primeFactors_pow m two_ne_zero]
    have hconst : ((16 : ℚ) / 17) ^ m.primeFactors.card =
        ∏ _p ∈ m.primeFactors, ((16 : ℚ) / 17) := by
      rw [Finset.prod_const]
    rw [hconst]
    refine Finset.prod_le_prod (fun _ _ => by norm_num) fun p hp => ?_
    have hp17 : (17 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hge p hp
    have hp_pos : (0 : ℚ) < p := by linarith
    rw [le_sub_iff_add_le, inv_eq_one_div]
    have : (1 : ℚ) / p ≤ 1 / 17 := one_div_le_one_div_of_le (by norm_num) hp17
    linarith
  have hpow_le : ((16 : ℚ) / 17) ^ 7 ≤ ((16 : ℚ) / 17) ^ m.primeFactors.card := by
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num : ((16 : ℚ) / 17) ≤ 1) hcard
  have hprod_ge : ((16 : ℚ) / 17) ^ 7 ≤
      ∏ p ∈ (m ^ 2).primeFactors, (1 - (p : ℚ)⁻¹) := le_trans hpow_le hprod_ge_k
  have hphi_q : (268435456 : ℚ) * (m ^ 2 : ℕ) ≤ 410338673 * (Nat.totient (m ^ 2) : ℕ) := by
    have htot : (Nat.totient (m ^ 2) : ℚ) =
        (m ^ 2 : ℕ) * ∏ p ∈ (m ^ 2).primeFactors, (1 - (p : ℚ)⁻¹) :=
      Nat.totient_eq_mul_prod_factors (m ^ 2)
    have hA_nn : (0 : ℚ) ≤ (m ^ 2 : ℕ) := Nat.cast_nonneg _
    have hmul := mul_le_mul_of_nonneg_left hprod_ge hA_nn
    rw [← htot] at hmul
    norm_num at hmul ⊢
    linarith
  have hphi_nat : 268435456 * m ^ 2 ≤ 410338673 * Nat.totient (m ^ 2) := by
    exact_mod_cast hphi_q
  have hbound : (m ^ 2 + Nat.totient (m ^ 2)) * Nat.totient (m ^ 2) ≤ (m ^ 2) ^ 2 := by
    rw [← heq]
    exact OMA.R_oeis_a228947_R1_H3_R2.sigma_mul_totient_le_sq (m ^ 2)
  have h1q : (268435456 : ℚ) * (m ^ 2 : ℕ) ≤ 410338673 * (Nat.totient (m ^ 2) : ℚ) := by
    exact_mod_cast hphi_nat
  have h2q : ((m ^ 2 : ℕ) + (Nat.totient (m ^ 2) : ℚ)) * (Nat.totient (m ^ 2) : ℚ) ≤
      ((m ^ 2 : ℕ) : ℚ) ^ 2 := by
    exact_mod_cast hbound
  have hXpos : (0 : ℚ) < (m ^ 2 : ℕ) := by
    exact_mod_cast sq_pos_of_pos hm_pos
  nlinarith [h1q, h2q, hXpos]


lemma no_card_le8_ge_nineteen {m : ℕ} (hm_pos : 0 < m)
    (hcard : m.primeFactors.card ≤ 8)
    (hge : ∀ p ∈ m.primeFactors, 19 ≤ p)
    (heq : sigma 1 (m ^ 2) = m ^ 2 + Nat.totient (m ^ 2)) : False := by
  have hprod_ge_k : ((18 : ℚ) / 19) ^ m.primeFactors.card ≤
      ∏ p ∈ (m ^ 2).primeFactors, (1 - (p : ℚ)⁻¹) := by
    rw [Nat.primeFactors_pow m two_ne_zero]
    have hconst : ((18 : ℚ) / 19) ^ m.primeFactors.card =
        ∏ _p ∈ m.primeFactors, ((18 : ℚ) / 19) := by
      rw [Finset.prod_const]
    rw [hconst]
    refine Finset.prod_le_prod (fun _ _ => by norm_num) fun p hp => ?_
    have hp19 : (19 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hge p hp
    have hp_pos : (0 : ℚ) < p := by linarith
    rw [le_sub_iff_add_le, inv_eq_one_div]
    have : (1 : ℚ) / p ≤ 1 / 19 := one_div_le_one_div_of_le (by norm_num) hp19
    linarith
  have hpow_le : ((18 : ℚ) / 19) ^ 8 ≤ ((18 : ℚ) / 19) ^ m.primeFactors.card := by
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num : ((18 : ℚ) / 19) ≤ 1) hcard
  have hprod_ge : ((18 : ℚ) / 19) ^ 8 ≤
      ∏ p ∈ (m ^ 2).primeFactors, (1 - (p : ℚ)⁻¹) := le_trans hpow_le hprod_ge_k
  have hphi_q : (11019960576 : ℚ) * (m ^ 2 : ℕ) ≤ 16983563041 * (Nat.totient (m ^ 2) : ℕ) := by
    have htot : (Nat.totient (m ^ 2) : ℚ) =
        (m ^ 2 : ℕ) * ∏ p ∈ (m ^ 2).primeFactors, (1 - (p : ℚ)⁻¹) :=
      Nat.totient_eq_mul_prod_factors (m ^ 2)
    have hA_nn : (0 : ℚ) ≤ (m ^ 2 : ℕ) := Nat.cast_nonneg _
    have hmul := mul_le_mul_of_nonneg_left hprod_ge hA_nn
    rw [← htot] at hmul
    norm_num at hmul ⊢
    linarith
  have hphi_nat : 11019960576 * m ^ 2 ≤ 16983563041 * Nat.totient (m ^ 2) := by
    exact_mod_cast hphi_q
  have hbound : (m ^ 2 + Nat.totient (m ^ 2)) * Nat.totient (m ^ 2) ≤ (m ^ 2) ^ 2 := by
    rw [← heq]
    exact OMA.R_oeis_a228947_R1_H3_R2.sigma_mul_totient_le_sq (m ^ 2)
  have h1q : (11019960576 : ℚ) * (m ^ 2 : ℕ) ≤ 16983563041 * (Nat.totient (m ^ 2) : ℚ) := by
    exact_mod_cast hphi_nat
  have h2q : ((m ^ 2 : ℕ) + (Nat.totient (m ^ 2) : ℚ)) * (Nat.totient (m ^ 2) : ℚ) ≤
      ((m ^ 2 : ℕ) : ℚ) ^ 2 := by
    exact_mod_cast hbound
  have hXpos : (0 : ℚ) < (m ^ 2 : ℕ) := by
    exact_mod_cast sq_pos_of_pos hm_pos
  nlinarith [h1q, h2q, hXpos]


lemma no_card_le10_ge_twentythree {m : ℕ} (hm_pos : 0 < m)
    (hcard : m.primeFactors.card ≤ 10)
    (hge : ∀ p ∈ m.primeFactors, 23 ≤ p)
    (heq : sigma 1 (m ^ 2) = m ^ 2 + Nat.totient (m ^ 2)) : False := by
  have hprod_ge_k : ((22 : ℚ) / 23) ^ m.primeFactors.card ≤
      ∏ p ∈ (m ^ 2).primeFactors, (1 - (p : ℚ)⁻¹) := by
    rw [Nat.primeFactors_pow m two_ne_zero]
    have hconst : ((22 : ℚ) / 23) ^ m.primeFactors.card =
        ∏ _p ∈ m.primeFactors, ((22 : ℚ) / 23) := by
      rw [Finset.prod_const]
    rw [hconst]
    refine Finset.prod_le_prod (fun _ _ => by norm_num) fun p hp => ?_
    have hp23 : (23 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hge p hp
    have hp_pos : (0 : ℚ) < p := by linarith
    rw [le_sub_iff_add_le, inv_eq_one_div]
    have : (1 : ℚ) / p ≤ 1 / 23 := one_div_le_one_div_of_le (by norm_num) hp23
    linarith
  have hpow_le : ((22 : ℚ) / 23) ^ 10 ≤ ((22 : ℚ) / 23) ^ m.primeFactors.card := by
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num : ((22 : ℚ) / 23) ≤ 1) hcard
  have hprod_ge : ((22 : ℚ) / 23) ^ 10 ≤
      ∏ p ∈ (m ^ 2).primeFactors, (1 - (p : ℚ)⁻¹) := le_trans hpow_le hprod_ge_k
  have hphi_q : (26559922791424 : ℚ) * (m ^ 2 : ℕ) ≤ 41426511213649 * (Nat.totient (m ^ 2) : ℕ) := by
    have htot : (Nat.totient (m ^ 2) : ℚ) =
        (m ^ 2 : ℕ) * ∏ p ∈ (m ^ 2).primeFactors, (1 - (p : ℚ)⁻¹) :=
      Nat.totient_eq_mul_prod_factors (m ^ 2)
    have hA_nn : (0 : ℚ) ≤ (m ^ 2 : ℕ) := Nat.cast_nonneg _
    have hmul := mul_le_mul_of_nonneg_left hprod_ge hA_nn
    rw [← htot] at hmul
    norm_num at hmul ⊢
    linarith
  have hphi_nat : 26559922791424 * m ^ 2 ≤ 41426511213649 * Nat.totient (m ^ 2) := by
    exact_mod_cast hphi_q
  have hbound : (m ^ 2 + Nat.totient (m ^ 2)) * Nat.totient (m ^ 2) ≤ (m ^ 2) ^ 2 := by
    rw [← heq]
    exact OMA.R_oeis_a228947_R1_H3_R2.sigma_mul_totient_le_sq (m ^ 2)
  have h1q : (26559922791424 : ℚ) * (m ^ 2 : ℕ) ≤ 41426511213649 * (Nat.totient (m ^ 2) : ℚ) := by
    exact_mod_cast hphi_nat
  have h2q : ((m ^ 2 : ℕ) + (Nat.totient (m ^ 2) : ℚ)) * (Nat.totient (m ^ 2) : ℚ) ≤
      ((m ^ 2 : ℕ) : ℚ) ^ 2 := by
    exact_mod_cast hbound
  have hXpos : (0 : ℚ) < (m ^ 2 : ℕ) := by
    exact_mod_cast sq_pos_of_pos hm_pos
  nlinarith [h1q, h2q, hXpos]

lemma no_card_le13_ge_twentynine {m : ℕ} (hm_pos : 0 < m)
    (hcard : m.primeFactors.card ≤ 13)
    (hge : ∀ p ∈ m.primeFactors, 29 ≤ p)
    (heq : sigma 1 (m ^ 2) = m ^ 2 + Nat.totient (m ^ 2)) : False := by
  have hprod_ge_k : ((28 : ℚ) / 29) ^ m.primeFactors.card ≤
      ∏ p ∈ (m ^ 2).primeFactors, (1 - (p : ℚ)⁻¹) := by
    rw [Nat.primeFactors_pow m two_ne_zero]
    have hconst : ((28 : ℚ) / 29) ^ m.primeFactors.card =
        ∏ _p ∈ m.primeFactors, ((28 : ℚ) / 29) := by
      rw [Finset.prod_const]
    rw [hconst]
    refine Finset.prod_le_prod (fun _ _ => by norm_num) fun p hp => ?_
    have hp29 : (29 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hge p hp
    have hp_pos : (0 : ℚ) < p := by linarith
    rw [le_sub_iff_add_le, inv_eq_one_div]
    have : (1 : ℚ) / p ≤ 1 / 29 := one_div_le_one_div_of_le (by norm_num) hp29
    linarith
  have hpow_le : ((28 : ℚ) / 29) ^ 13 ≤ ((28 : ℚ) / 29) ^ m.primeFactors.card := by
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num : ((28 : ℚ) / 29) ≤ 1) hcard
  have hprod_ge : ((28 : ℚ) / 29) ^ 13 ≤
      ∏ p ∈ (m ^ 2).primeFactors, (1 - (p : ℚ)⁻¹) := le_trans hpow_le hprod_ge_k
  have hphi_q : (6502111422497947648 : ℚ) * (m ^ 2 : ℕ) ≤ 10260628712958602189 * (Nat.totient (m ^ 2) : ℕ) := by
    have htot : (Nat.totient (m ^ 2) : ℚ) =
        (m ^ 2 : ℕ) * ∏ p ∈ (m ^ 2).primeFactors, (1 - (p : ℚ)⁻¹) :=
      Nat.totient_eq_mul_prod_factors (m ^ 2)
    have hA_nn : (0 : ℚ) ≤ (m ^ 2 : ℕ) := Nat.cast_nonneg _
    have hmul := mul_le_mul_of_nonneg_left hprod_ge hA_nn
    rw [← htot] at hmul
    norm_num at hmul ⊢
    linarith
  have hphi_nat : 6502111422497947648 * m ^ 2 ≤ 10260628712958602189 * Nat.totient (m ^ 2) := by
    exact_mod_cast hphi_q
  have hbound : (m ^ 2 + Nat.totient (m ^ 2)) * Nat.totient (m ^ 2) ≤ (m ^ 2) ^ 2 := by
    rw [← heq]
    exact OMA.R_oeis_a228947_R1_H3_R2.sigma_mul_totient_le_sq (m ^ 2)
  have h1q : (6502111422497947648 : ℚ) * (m ^ 2 : ℕ) ≤ 10260628712958602189 * (Nat.totient (m ^ 2) : ℚ) := by
    exact_mod_cast hphi_nat
  have h2q : ((m ^ 2 : ℕ) + (Nat.totient (m ^ 2) : ℚ)) * (Nat.totient (m ^ 2) : ℚ) ≤
      ((m ^ 2 : ℕ) : ℚ) ^ 2 := by
    exact_mod_cast hbound
  have hXpos : (0 : ℚ) < (m ^ 2 : ℕ) := by
    exact_mod_cast sq_pos_of_pos hm_pos
  nlinarith [h1q, h2q, hXpos]

lemma no_card_le14_ge_thirtyone {m : ℕ} (hm_pos : 0 < m)
    (hcard : m.primeFactors.card ≤ 14)
    (hge : ∀ p ∈ m.primeFactors, 31 ≤ p)
    (heq : sigma 1 (m ^ 2) = m ^ 2 + Nat.totient (m ^ 2)) : False := by
  have hprod_ge_k : ((30 : ℚ) / 31) ^ m.primeFactors.card ≤
      ∏ p ∈ (m ^ 2).primeFactors, (1 - (p : ℚ)⁻¹) := by
    rw [Nat.primeFactors_pow m two_ne_zero]
    have hconst : ((30 : ℚ) / 31) ^ m.primeFactors.card =
        ∏ _p ∈ m.primeFactors, ((30 : ℚ) / 31) := by
      rw [Finset.prod_const]
    rw [hconst]
    refine Finset.prod_le_prod (fun _ _ => by norm_num) fun p hp => ?_
    have hp31 : (31 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hge p hp
    have hp_pos : (0 : ℚ) < p := by linarith
    rw [le_sub_iff_add_le, inv_eq_one_div]
    have : (1 : ℚ) / p ≤ 1 / 31 := one_div_le_one_div_of_le (by norm_num) hp31
    linarith
  have hpow_le : ((30 : ℚ) / 31) ^ 14 ≤ ((30 : ℚ) / 31) ^ m.primeFactors.card := by
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num : ((30 : ℚ) / 31) ≤ 1) hcard
  have hprod_ge : ((30 : ℚ) / 31) ^ 14 ≤
      ∏ p ∈ (m ^ 2).primeFactors, (1 - (p : ℚ)⁻¹) := le_trans hpow_le hprod_ge_k
  have hphi_q : (478296900000000000000 : ℚ) * (m ^ 2 : ℕ) ≤ 756943935220796320321 * (Nat.totient (m ^ 2) : ℕ) := by
    have htot : (Nat.totient (m ^ 2) : ℚ) =
        (m ^ 2 : ℕ) * ∏ p ∈ (m ^ 2).primeFactors, (1 - (p : ℚ)⁻¹) :=
      Nat.totient_eq_mul_prod_factors (m ^ 2)
    have hA_nn : (0 : ℚ) ≤ (m ^ 2 : ℕ) := Nat.cast_nonneg _
    have hmul := mul_le_mul_of_nonneg_left hprod_ge hA_nn
    rw [← htot] at hmul
    norm_num at hmul ⊢
    linarith
  have hphi_nat : 478296900000000000000 * m ^ 2 ≤ 756943935220796320321 * Nat.totient (m ^ 2) := by
    exact_mod_cast hphi_q
  have hbound : (m ^ 2 + Nat.totient (m ^ 2)) * Nat.totient (m ^ 2) ≤ (m ^ 2) ^ 2 := by
    rw [← heq]
    exact OMA.R_oeis_a228947_R1_H3_R2.sigma_mul_totient_le_sq (m ^ 2)
  have h1q : (478296900000000000000 : ℚ) * (m ^ 2 : ℕ) ≤ 756943935220796320321 * (Nat.totient (m ^ 2) : ℚ) := by
    exact_mod_cast hphi_nat
  have h2q : ((m ^ 2 : ℕ) + (Nat.totient (m ^ 2) : ℚ)) * (Nat.totient (m ^ 2) : ℚ) ≤
      ((m ^ 2 : ℕ) : ℚ) ^ 2 := by
    exact_mod_cast hbound
  have hXpos : (0 : ℚ) < (m ^ 2 : ℕ) := by
    exact_mod_cast sq_pos_of_pos hm_pos
  nlinarith [h1q, h2q, hXpos]
/-- Five-prime-plus branch with 5|m and its forced mod-5 prime factor. -/
def H1 : Prop := ∀ m : ℕ, Odd m → 5 ≤ m.primeFactors.card → 5 ∣ m →
    (∃ p ∈ m.primeFactors, p % 5 = 1 ∧ m.factorization p % 5 = 2) →
    ArithmeticFunction.sigma 1 (m ^ 2) ≠ m ^ 2 + Nat.totient (m ^ 2)

/-- Five-prime-plus branch with 5 ∤ m, 7|m and its forced mod-7 prime factor. -/
def H2 : Prop := ∀ m : ℕ, Odd m → 5 ≤ m.primeFactors.card → ¬ 5 ∣ m → 7 ∣ m →
    (∃ p ∈ m.primeFactors,
      (p % 7 = 1 ∧ m.factorization p % 7 = 3) ∨
        ((p % 7 = 2 ∨ p % 7 = 4) ∧ m.factorization p % 3 = 1)) →
    ArithmeticFunction.sigma 1 (m ^ 2) ≠ m ^ 2 + Nat.totient (m ^ 2)

/-- Five-prime-plus branch with 5 ∤ m, 7 ∤ m, 11|m and its forced mod-11 factor. -/
def H3 : Prop := ∀ m : ℕ, Odd m → 5 ≤ m.primeFactors.card → ¬ 5 ∣ m → ¬ 7 ∣ m → 11 ∣ m →
    (∃ p ∈ m.primeFactors,
      (p % 11 = 1 ∧ m.factorization p % 11 = 5) ∨
        ((p % 11 = 3 ∨ p % 11 = 4 ∨ p % 11 = 5 ∨ p % 11 = 9) ∧
          m.factorization p % 5 = 2)) →
    ArithmeticFunction.sigma 1 (m ^ 2) ≠ m ^ 2 + Nat.totient (m ^ 2)

/-- Branch: omega>=6, 3,5,7,11 not dividing m, 13|m with forced mod-13 factor. -/
def H4 : Prop := ∀ m : ℕ, Odd m → 6 ≤ m.primeFactors.card →
    ¬ 3 ∣ m → ¬ 5 ∣ m → ¬ 7 ∣ m → ¬ 11 ∣ m → 13 ∣ m →
    (∃ p ∈ m.primeFactors,
      (p % 13 = 1 ∧ m.factorization p % 13 = 6) ∨
        ((p % 13 = 3 ∨ p % 13 = 9) ∧ m.factorization p % 3 = 1)) →
    ArithmeticFunction.sigma 1 (m ^ 2) ≠ m ^ 2 + Nat.totient (m ^ 2)

/-- Branch H5a: omega>=5, 3|m, 5,7,11 not dividing m, 13|m, with forced mod-3 and mod-13 primes. -/
def H5a : Prop := ∀ m : ℕ, Odd m → 5 ≤ m.primeFactors.card →
    3 ∣ m → ¬ 5 ∣ m → ¬ 7 ∣ m → ¬ 11 ∣ m →
    (∃ p ∈ m.primeFactors, p % 3 = 1 ∧ m.factorization p % 3 = 1) →
    13 ∣ m →
    (∃ p ∈ m.primeFactors,
      (p % 13 = 1 ∧ m.factorization p % 13 = 6) ∨
        ((p % 13 = 3 ∨ p % 13 = 9) ∧ m.factorization p % 3 = 1)) →
    ArithmeticFunction.sigma 1 (m ^ 2) ≠ m ^ 2 + Nat.totient (m ^ 2)

/-- Branch H5b: omega>=5, 3|m, 5,7,11,13 not dividing m, with the forced mod-3 prime. -/
def H5b : Prop := ∀ m : ℕ, Odd m → 5 ≤ m.primeFactors.card →
    3 ∣ m → ¬ 5 ∣ m → ¬ 7 ∣ m → ¬ 11 ∣ m →
    (∃ p ∈ m.primeFactors, p % 3 = 1 ∧ m.factorization p % 3 = 1) →
    ¬ 13 ∣ m →
    ArithmeticFunction.sigma 1 (m ^ 2) ≠ m ^ 2 + Nat.totient (m ^ 2)

/-- Branch: omega>=8, 3,5,7,11,13 not dividing m, 17|m with forced mod-17 factor. -/
def H6 : Prop := ∀ m : ℕ, Odd m → 8 ≤ m.primeFactors.card →
    ¬ 3 ∣ m → ¬ 5 ∣ m → ¬ 7 ∣ m → ¬ 11 ∣ m → ¬ 13 ∣ m → 17 ∣ m →
    (∃ p ∈ m.primeFactors, p % 17 = 1 ∧ m.factorization p % 17 = 8) →
    ArithmeticFunction.sigma 1 (m ^ 2) ≠ m ^ 2 + Nat.totient (m ^ 2)

/-- Branch: omega>=9, 3,5,7,11,13,17 not dividing m, 19|m with forced mod-19 factor. -/
def H7 : Prop := ∀ m : ℕ, Odd m → 9 ≤ m.primeFactors.card →
    ¬ 3 ∣ m → ¬ 5 ∣ m → ¬ 7 ∣ m → ¬ 11 ∣ m → ¬ 13 ∣ m → ¬ 17 ∣ m → 19 ∣ m →
    (∃ p ∈ m.primeFactors,
      (p % 19 = 1 ∧ m.factorization p % 19 = 9) ∨
        ((p % 19 = 7 ∨ p % 19 = 11) ∧ m.factorization p % 3 = 1) ∨
        ((p % 19 = 4 ∨ p % 19 = 5 ∨ p % 19 = 6 ∨ p % 19 = 9 ∨
          p % 19 = 16 ∨ p % 19 = 17) ∧ m.factorization p % 9 = 4)) →
    ArithmeticFunction.sigma 1 (m ^ 2) ≠ m ^ 2 + Nat.totient (m ^ 2)

/-- Branch: omega>=11, 3,5,7,11,13,17,19 not dividing m, 23|m with forced mod-23 factor. -/
def H8 : Prop := ∀ m : ℕ, Odd m → 11 ≤ m.primeFactors.card →
    ¬ 3 ∣ m → ¬ 5 ∣ m → ¬ 7 ∣ m → ¬ 11 ∣ m → ¬ 13 ∣ m → ¬ 17 ∣ m → ¬ 19 ∣ m → 23 ∣ m →
    (∃ p ∈ m.primeFactors,
      (p % 23 = 1 ∧ m.factorization p % 23 = 11) ∨
        ((p % 23 = 2 ∨ p % 23 = 3 ∨ p % 23 = 4 ∨ p % 23 = 6 ∨ p % 23 = 8 ∨
          p % 23 = 9 ∨ p % 23 = 12 ∨ p % 23 = 13 ∨ p % 23 = 16 ∨ p % 23 = 18) ∧
          m.factorization p % 11 = 5)) →
    ArithmeticFunction.sigma 1 (m ^ 2) ≠ m ^ 2 + Nat.totient (m ^ 2)

/-- Branch: omega>=14, 3,5,7,11,13,17,19,23 not dividing m, 29|m with forced mod-29 factor. -/
def H9 : Prop := ∀ m : ℕ, Odd m → 14 ≤ m.primeFactors.card →
    ¬ 3 ∣ m → ¬ 5 ∣ m → ¬ 7 ∣ m → ¬ 11 ∣ m → ¬ 13 ∣ m → ¬ 17 ∣ m → ¬ 19 ∣ m → ¬ 23 ∣ m → 29 ∣ m →
    (∃ p ∈ m.primeFactors,
      (p % 29 = 1 ∧ m.factorization p % 29 = 14) ∨
        ((p % 29 = 7 ∨ p % 29 = 16 ∨ p % 29 = 20 ∨ p % 29 = 23 ∨
          p % 29 = 24 ∨ p % 29 = 25) ∧ m.factorization p % 7 = 3)) →
    ArithmeticFunction.sigma 1 (m ^ 2) ≠ m ^ 2 + Nat.totient (m ^ 2)

/-- Final branch: omega>=15, all primes at least 31, with the global product constraint. -/
def H10 : Prop := ∀ m : ℕ, Odd m → 15 ≤ m.primeFactors.card →
    ¬ 3 ∣ m → ¬ 5 ∣ m → ¬ 7 ∣ m → ¬ 11 ∣ m → ¬ 13 ∣ m → ¬ 17 ∣ m → ¬ 19 ∣ m → ¬ 23 ∣ m → ¬ 29 ∣ m →
    (∏ p ∈ m.primeFactors, (1 + (p : ℚ)⁻¹ + ((p : ℚ)⁻¹) ^ 2) ≤
      1 + ∏ p ∈ m.primeFactors, (1 - (p : ℚ)⁻¹)) →
    ArithmeticFunction.sigma 1 (m ^ 2) ≠ m ^ 2 + Nat.totient (m ^ 2)

lemma pow_four_mod_five {p : ℕ} (hp : p % 5 = 2 ∨ p % 5 = 3 ∨ p % 5 = 4) :
    p ^ 4 % 5 = 1 := by
  rcases hp with h | h | h <;>
    rw [Nat.pow_mod, h] <;> norm_num

lemma block_four_mod_five {p : ℕ} (hp : p % 5 = 2 ∨ p % 5 = 3 ∨ p % 5 = 4) :
    (∑ i ∈ Finset.range 4, p ^ i) % 5 = 0 := by
  have hs : (∑ i ∈ Finset.range 4, p ^ i) = 1 + p + p ^ 2 + p ^ 3 := by
    simp [Finset.sum_range_succ, add_assoc]
  rw [hs]
  rcases hp with h | h | h
  · have h2 : p ^ 2 % 5 = 4 := by rw [Nat.pow_mod, h]
    have h3 : p ^ 3 % 5 = 3 := by rw [Nat.pow_mod, h]
    omega
  · have h2 : p ^ 2 % 5 = 4 := by rw [Nat.pow_mod, h]
    have h3 : p ^ 3 % 5 = 2 := by rw [Nat.pow_mod, h]
    omega
  · have h2 : p ^ 2 % 5 = 1 := by rw [Nat.pow_mod, h]
    have h3 : p ^ 3 % 5 = 4 := by rw [Nat.pow_mod, h]
    omega

lemma pow_four_mul_mod_five {p : ℕ} (hp : p % 5 = 2 ∨ p % 5 = 3 ∨ p % 5 = 4)
    (k : ℕ) : p ^ (4 * k) % 5 = 1 := by
  rw [pow_mul, Nat.pow_mod, pow_four_mod_five hp, one_pow, Nat.mod_eq_of_lt (by norm_num)]

lemma sum_four_mul_mod_five {p : ℕ} (hp : p % 5 = 2 ∨ p % 5 = 3 ∨ p % 5 = 4)
    (k : ℕ) : (∑ i ∈ Finset.range (4 * k), p ^ i) % 5 = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 4 * (k + 1) = 4 * k + 4 by ring, Finset.sum_range_add]
    have hblock : (∑ i ∈ Finset.range 4, p ^ (4 * k + i)) =
        p ^ (4 * k) * (∑ i ∈ Finset.range 4, p ^ i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [pow_add]
    rw [Nat.add_mod, ih, Nat.zero_add, hblock, Nat.mul_mod, block_four_mod_five hp,
      Nat.mul_zero, Nat.zero_mod]

lemma sum_four_k_add_one {p : ℕ} (hp : p % 5 = 2 ∨ p % 5 = 3 ∨ p % 5 = 4)
    (k : ℕ) : (∑ i ∈ Finset.range (4 * k + 1), p ^ i) % 5 = 1 := by
  have hsplit : (∑ i ∈ Finset.range (4 * k + 1), p ^ i) =
      (∑ i ∈ Finset.range (4 * k), p ^ i) + p ^ (4 * k) := by
    rw [Finset.sum_range_succ]
  rw [hsplit, Nat.add_mod, sum_four_mul_mod_five hp k, Nat.zero_add,
    pow_four_mul_mod_five hp k, Nat.mod_eq_of_lt (by norm_num)]

lemma sum_four_k_add_three {p : ℕ} (hp : p % 5 = 2 ∨ p % 5 = 3 ∨ p % 5 = 4)
    (k : ℕ) :
    (∑ i ∈ Finset.range (4 * k + 3), p ^ i) % 5 = (1 + p + p ^ 2) % 5 := by
  have hsplit : (∑ i ∈ Finset.range (4 * k + 3), p ^ i) =
      (∑ i ∈ Finset.range (4 * k), p ^ i) +
        (∑ i ∈ Finset.range 3, p ^ (4 * k + i)) := by
    rw [show 4 * k + 3 = 4 * k + 3 by ring, Finset.sum_range_add]
  have hblock : (∑ i ∈ Finset.range 3, p ^ (4 * k + i)) =
      p ^ (4 * k) * (∑ i ∈ Finset.range 3, p ^ i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_add]
  have hthree : (∑ i ∈ Finset.range 3, p ^ i) = 1 + p + p ^ 2 := by
    simp [Finset.sum_range_succ, add_assoc]
  rw [hsplit, Nat.add_mod, sum_four_mul_mod_five hp k, Nat.zero_add, hblock, hthree,
    Nat.mul_mod, pow_four_mul_mod_five hp k, Nat.one_mul]
  simp only [Nat.mod_mod]

lemma geom_zero_mod_five {p : ℕ} (hp : p % 5 = 0) (n : ℕ) :
    (∑ i ∈ Finset.range n, p ^ i) % 5 = if n = 0 then 0 else 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih, if_neg (Nat.succ_ne_zero n)]
    by_cases hn : n = 0
    · subst n
      simp
    · have hpow : p ^ n % 5 = 0 := by
        rw [Nat.pow_mod, hp]
        have hnpos : 0 < n := Nat.pos_of_ne_zero hn
        simp [hnpos.ne']
      rw [if_neg hn, hpow, Nat.add_zero]

lemma geom_one_mod_five {p : ℕ} (hp : p % 5 = 1) (n : ℕ) :
    (∑ i ∈ Finset.range n, p ^ i) % 5 = n % 5 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih, Nat.pow_mod, hp]
    simp only [one_pow]
    omega

lemma geom_sum_five_residue {p e : ℕ} (hp : p % 5 = 2 ∨ p % 5 = 3 ∨ p % 5 = 4) :
    (∑ i ∈ Finset.range (2 * e + 1), p ^ i) % 5 ≠ 0 := by
  rcases Nat.even_or_odd e with ⟨k, hk⟩ | ⟨k, hk⟩
  · have he : e = 2 * k := by omega
    rw [he, show 2 * (2 * k) + 1 = 4 * k + 1 by ring, sum_four_k_add_one hp k]
    norm_num
  · have he : e = 2 * k + 1 := by omega
    rw [he, show 2 * (2 * k + 1) + 1 = 4 * k + 3 by ring, sum_four_k_add_three hp k]
    rcases hp with h | h | h
    · have h2 : p ^ 2 % 5 = 4 := by rw [Nat.pow_mod, h]
      omega
    · have h2 : p ^ 2 % 5 = 4 := by rw [Nat.pow_mod, h]
      omega
    · have h2 : p ^ 2 % 5 = 1 := by rw [Nat.pow_mod, h]
      omega

lemma five_dvd_sigma_prime_pow {p e : ℕ} (hp : p.Prime) :
    5 ∣ sigma 1 (p ^ (2 * e)) ↔ p % 5 = 1 ∧ e % 5 = 2 := by
  rw [sigma_one_apply_prime_pow hp, Nat.dvd_iff_mod_eq_zero]
  have hpmod : p % 5 = 0 ∨ p % 5 = 1 ∨ p % 5 = 2 ∨ p % 5 = 3 ∨ p % 5 = 4 := by
    have := Nat.mod_lt p (by norm_num : 0 < 5)
    omega
  rcases hpmod with h | h | h | h | h
  · have hz := geom_zero_mod_five h (2 * e + 1)
    have hne : 2 * e + 1 ≠ 0 := by omega
    rw [hz, if_neg hne]
    simp [h]
  · rw [geom_one_mod_five h (2 * e + 1)]
    have : (2 * e + 1) % 5 = 0 ↔ e % 5 = 2 := by omega
    rw [this]
    simp [h]
  · have hne := geom_sum_five_residue (p := p) (e := e) (Or.inl h)
    simpa [hne, h]
  · have hne := geom_sum_five_residue (p := p) (e := e) (Or.inr (Or.inl h))
    simpa [hne, h]
  · have hne := geom_sum_five_residue (p := p) (e := e) (Or.inr (Or.inr h))
    simpa [hne, h]

lemma five_dvd_sigma_sq_iff (m : ℕ) (hm0 : m ≠ 0) :
    (5 ∣ sigma 1 (m ^ 2)) ↔
      ∃ p ∈ m.primeFactors, p % 5 = 1 ∧ m.factorization p % 5 = 2 := by
  classical
  have h2 : (2 : ℕ) ≠ 0 := by norm_num
  have hm2 : m ^ 2 ≠ 0 := pow_ne_zero 2 hm0
  have hex : ∀ p ∈ m.primeFactors, (m ^ 2).factorization p = 2 * m.factorization p := by
    intro p hp
    rw [Nat.factorization_pow]
    simp
  have hfac : sigma 1 (m ^ 2) =
      ∏ p ∈ m.primeFactors, sigma 1 (p ^ (2 * m.factorization p)) := by
    rw [isMultiplicative_sigma.multiplicative_factorization _ hm2,
      Nat.prod_factorization_eq_prod_primeFactors, Nat.primeFactors_pow m h2]
    refine Finset.prod_congr rfl (fun p hp => congr_arg (sigma 1) ?_)
    rw [hex p hp]
  rw [hfac]
  rw [show (5 : ℕ) = 5 by rfl]
  have hfiveprime : Nat.Prime 5 := by norm_num
  constructor
  · intro hdvd
    have := (Nat.prime_iff.mp hfiveprime).dvd_finsetProd_iff
      (S := m.primeFactors)
      (g := fun p => sigma 1 (p ^ (2 * m.factorization p)))
    rw [this] at hdvd
    obtain ⟨p, hp, hdiv⟩ := hdvd
    exact ⟨p, hp, (five_dvd_sigma_prime_pow (Nat.prime_of_mem_primeFactors hp)).mp hdiv⟩
  · rintro ⟨p, hp, hcond⟩
    have hdivp : 5 ∣ sigma 1 (p ^ (2 * m.factorization p)) :=
      (five_dvd_sigma_prime_pow (p := p) (e := m.factorization p)
        (Nat.prime_of_mem_primeFactors hp)).mpr hcond
    exact dvd_trans hdivp
      (Finset.dvd_prod_of_mem (fun q => sigma 1 (q ^ (2 * m.factorization q))) hp)

lemma totient_sq (m : ℕ) : Nat.totient (m ^ 2) = m * Nat.totient m := by
  rcases Nat.eq_zero_or_pos m with h | h
  · subst h
    simp
  have key := Nat.totient_gcd_mul_totient_mul m m
  rw [Nat.gcd_self] at key
  have hpos : 0 < Nat.totient m := Nat.totient_pos.2 h
  rw [sq]
  have : Nat.totient m * Nat.totient (m * m) = Nat.totient m * (m * Nat.totient m) := by
    rw [key]
    ring
  exact Nat.eq_of_mul_eq_mul_left hpos this

/-- Key new reduction fact: if `5 | m` and `m` solves the equation, then some
prime factor `p ≡ 1 (mod 5)` has exponent `≡ 2 (mod 5)`. -/
lemma five_dvd_imp_of_solution {m : ℕ} (hm : Odd m) (h5m : 5 ∣ m)
    (heq : sigma 1 (m ^ 2) = m ^ 2 + Nat.totient (m ^ 2)) :
    ∃ p ∈ m.primeFactors, p % 5 = 1 ∧ m.factorization p % 5 = 2 := by
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact absurd hm (by decide)
  have h5sig : 5 ∣ sigma 1 (m ^ 2) := by
    rw [heq, totient_sq, pow_two]
    exact dvd_add (dvd_mul_of_dvd_left h5m m) (dvd_mul_of_dvd_left h5m (Nat.totient m))
  exact (five_dvd_sigma_sq_iff m hm0).mp h5sig

/-- Sum over a full block of three vanishes mod 7 when p ≡ 2 or 4 (mod 7). -/
lemma pow_three_mod_seven {p : ℕ} (hp : p % 7 = 2 ∨ p % 7 = 4) : p ^ 3 % 7 = 1 := by
  rcases hp with h | h
  · rw [Nat.pow_mod, h]
  · rw [Nat.pow_mod, h]

lemma block_three_mod_seven {p : ℕ} (hp : p % 7 = 2 ∨ p % 7 = 4) :
    (∑ i ∈ Finset.range 3, p ^ i) % 7 = 0 := by
  have hs : (∑ i ∈ Finset.range 3, p ^ i) = 1 + p + p ^ 2 := by
    simp [Finset.sum_range_succ, add_assoc]
  rw [hs]
  rcases hp with h | h
  · have h2 : p ^ 2 % 7 = 4 := by rw [Nat.pow_mod, h]
    omega
  · have h2 : p ^ 2 % 7 = 2 := by rw [Nat.pow_mod, h]
    omega

lemma sum_three_mul_mod_seven {p : ℕ} (hp : p % 7 = 2 ∨ p % 7 = 4) (k : ℕ) :
    (∑ i ∈ Finset.range (3 * k), p ^ i) % 7 = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 3 * (k + 1) = 3 * k + 3 by ring, Finset.sum_range_add]
    have hblock : (∑ i ∈ Finset.range 3, p ^ (3 * k + i)) =
        p ^ (3 * k) * (∑ i ∈ Finset.range 3, p ^ i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [pow_add]
    rw [Nat.add_mod, ih, Nat.zero_add, hblock, Nat.mul_mod,
      block_three_mod_seven hp, Nat.mul_zero, Nat.zero_mod]

lemma sum_three_k_add_one_mod_seven {p : ℕ} (hp : p % 7 = 2 ∨ p % 7 = 4) (k : ℕ) :
    (∑ i ∈ Finset.range (3 * k + 1), p ^ i) % 7 = 1 := by
  have hsplit : (∑ i ∈ Finset.range (3 * k + 1), p ^ i) =
      (∑ i ∈ Finset.range (3 * k), p ^ i) + p ^ (3 * k) := by
    rw [Finset.sum_range_succ]
  have hpow : p ^ (3 * k) % 7 = 1 := by
    rw [pow_mul, Nat.pow_mod, pow_three_mod_seven hp, one_pow,
      Nat.mod_eq_of_lt (by norm_num)]
  rw [hsplit, Nat.add_mod, sum_three_mul_mod_seven hp k, Nat.zero_add, hpow]

lemma sum_three_k_add_two_mod_seven {p : ℕ} (hp : p % 7 = 2 ∨ p % 7 = 4) (k : ℕ) :
    (∑ i ∈ Finset.range (3 * k + 2), p ^ i) % 7 = (1 + p) % 7 := by
  have hsplit : (∑ i ∈ Finset.range (3 * k + 2), p ^ i) =
      (∑ i ∈ Finset.range (3 * k), p ^ i) +
        (∑ i ∈ Finset.range 2, p ^ (3 * k + i)) := by
    rw [show 3 * k + 2 = 3 * k + 2 by ring, Finset.sum_range_add]
  have hblock : (∑ i ∈ Finset.range 2, p ^ (3 * k + i)) =
      p ^ (3 * k) * (∑ i ∈ Finset.range 2, p ^ i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_add]
  have htwo : (∑ i ∈ Finset.range 2, p ^ i) = 1 + p := by
    simp [Finset.sum_range_succ, add_assoc]
  have hpow : p ^ (3 * k) % 7 = 1 := by
    rw [pow_mul, Nat.pow_mod, pow_three_mod_seven hp, one_pow,
      Nat.mod_eq_of_lt (by norm_num)]
  rw [hsplit, Nat.add_mod, sum_three_mul_mod_seven hp k, Nat.zero_add, hblock, htwo, Nat.mul_mod, hpow, Nat.one_mul]
  simp only [Nat.mod_mod]

lemma geom_order_three_mod_seven {p e : ℕ} (hp : p % 7 = 2 ∨ p % 7 = 4) :
    (∑ i ∈ Finset.range (2 * e + 1), p ^ i) % 7 = 0 ↔ e % 3 = 1 := by
  have hs : (∑ i ∈ Finset.range (2 * e + 1), p ^ i) % 7 =
      if e % 3 = 0 then 1 else if e % 3 = 1 then 0 else (1 + p) % 7 := by
    have hsplit : e = 3 * (e / 3) + e % 3 := by
      have := Nat.div_add_mod e 3
      omega
    have hr : e % 3 = 0 ∨ e % 3 = 1 ∨ e % 3 = 2 := by
      have := Nat.mod_lt e (by norm_num : 0 < 3)
      omega
    rcases hr with h | h | h
    · rw [h] at hsplit ⊢
      have hexp : 2 * e + 1 = 3 * (2 * (e / 3)) + 1 := by omega
      rw [hexp, sum_three_k_add_one_mod_seven hp]
      simp
    · rw [h] at hsplit ⊢
      have hexp : 2 * e + 1 = 3 * (2 * (e / 3) + 1) := by omega
      rw [hexp, sum_three_mul_mod_seven hp]
      simp
    · rw [h] at hsplit ⊢
      have hexp : 2 * e + 1 = 3 * (2 * (e / 3) + 1) + 2 := by omega
      rw [hexp, sum_three_k_add_two_mod_seven hp]
      simp
  rw [hs]
  have hr : e % 3 = 0 ∨ e % 3 = 1 ∨ e % 3 = 2 := by
    have := Nat.mod_lt e (by norm_num : 0 < 3)
    omega
  rcases hr with h | h | h
  · simp [h]
  · simp [h]
  · have h1p : (1 + p) % 7 ≠ 0 := by
      rcases hp with hp2 | hp4
      · omega
      · omega
    simp [h, h1p]

lemma geom_zero_mod_seven {p : ℕ} (hp : p % 7 = 0) (n : ℕ) :
    (∑ i ∈ Finset.range n, p ^ i) % 7 = if n = 0 then 0 else 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih, if_neg (Nat.succ_ne_zero n)]
    by_cases hn : n = 0
    · subst n
      simp
    · have hpow : p ^ n % 7 = 0 := by
        rw [Nat.pow_mod, hp]
        have hnpos : 0 < n := Nat.pos_of_ne_zero hn
        simp [hnpos.ne']
      rw [if_neg hn, hpow, Nat.add_zero]

lemma geom_one_mod_seven {p : ℕ} (hp : p % 7 = 1) (n : ℕ) :
    (∑ i ∈ Finset.range n, p ^ i) % 7 = n % 7 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih, Nat.pow_mod, hp]
    simp only [one_pow]
    omega

lemma pow_two_mod_seven_neg_one {p : ℕ} (hp : p % 7 = 6) : p ^ 2 % 7 = 1 := by
  rw [pow_two, Nat.mul_mod, hp]

lemma pow_even_mod_seven_neg_one {p : ℕ} (hp : p % 7 = 6) (k : ℕ) :
    p ^ (2 * k) % 7 = 1 := by
  rw [pow_mul, Nat.pow_mod, pow_two_mod_seven_neg_one hp, one_pow,
    Nat.mod_eq_of_lt (by norm_num)]

lemma pow_odd_mod_seven_neg_one {p : ℕ} (hp : p % 7 = 6) (k : ℕ) :
    p ^ (2 * k + 1) % 7 = 6 := by
  rw [show 2 * k + 1 = 1 + 2 * k by ring, pow_add, pow_one, Nat.mul_mod, hp,
    pow_even_mod_seven_neg_one hp]

lemma geom_neg_one_mod_seven {p : ℕ} (hp : p % 7 = 6) (e : ℕ) :
    (∑ i ∈ Finset.range (2 * e + 1), p ^ i) % 7 = 1 := by
  induction e with
  | zero => simp
  | succ e ih =>
    have hsplit : (∑ i ∈ Finset.range (2 * (e + 1) + 1), p ^ i) =
        (∑ i ∈ Finset.range (2 * e + 1), p ^ i) +
          p ^ (2 * e + 1) + p ^ (2 * e + 2) := by
      rw [show 2 * (e + 1) + 1 = 2 * e + 1 + 1 + 1 by ring,
        Finset.sum_range_succ, Finset.sum_range_succ, add_assoc]
    rw [hsplit]
    have h1 := ih
    have h2 := pow_odd_mod_seven_neg_one hp e
    have h3' : p ^ (2 * e + 2) % 7 = 1 := by
      simpa [show 2 * (e + 1) = 2 * e + 2 by ring] using pow_even_mod_seven_neg_one hp (e + 1)
    omega

lemma pow_six_mod_seven {p : ℕ} (hp : p % 7 = 3 ∨ p % 7 = 5) : p ^ 6 % 7 = 1 := by
  rcases hp with h | h
  · rw [Nat.pow_mod, h]
  · rw [Nat.pow_mod, h]

lemma pow_odd_mod_seven_ne_one {p : ℕ} (hp : p % 7 = 3 ∨ p % 7 = 5) (e : ℕ) :
    p ^ (2 * e + 1) % 7 ≠ 1 := by
  let q := e / 3
  let r := e % 3
  have hdecomp : e = 3 * q + r := by
    have := Nat.div_add_mod e 3
    dsimp [q, r]
    omega
  have hr : r = 0 ∨ r = 1 ∨ r = 2 := by
    dsimp [r]
    have := Nat.mod_lt e (by norm_num : 0 < 3)
    omega
  have hp6 := pow_six_mod_seven hp
  have hpowmod : p ^ (2 * e + 1) % 7 = p ^ (2 * r + 1) % 7 := by
    have h1 : p ^ (2 * e + 1) = p ^ (6 * q) * p ^ (2 * r + 1) := by
      have hexp : 2 * e + 1 = 6 * q + (2 * r + 1) := by omega
      rw [hexp, pow_add]
    rw [h1, Nat.mul_mod, show p ^ (6 * q) = (p ^ 6) ^ q by rw [pow_mul],
      Nat.pow_mod, hp6]
    simp [Nat.mod_mod]
  rw [hpowmod]
  rcases hr with h | h | h
  · rw [h]
    rcases hp with hp3 | hp5
    · simp [hp3]
    · simp [hp5]
  · rw [h]
    rcases hp with hp3 | hp5
    · rw [Nat.pow_mod, hp3]; norm_num
    · rw [Nat.pow_mod, hp5]; norm_num
  · rw [h]
    rcases hp with hp3 | hp5
    · rw [Nat.pow_mod, hp3]; norm_num
    · rw [Nat.pow_mod, hp5]; norm_num

lemma seven_dvd_sigma_prime_pow {p e : ℕ} (hp : p.Prime) :
    7 ∣ sigma 1 (p ^ (2 * e)) ↔
      (p % 7 = 1 ∧ e % 7 = 3) ∨ ((p % 7 = 2 ∨ p % 7 = 4) ∧ e % 3 = 1) := by
  rw [sigma_one_apply_prime_pow hp, Nat.dvd_iff_mod_eq_zero]
  have hpmod : p % 7 = 0 ∨ p % 7 = 1 ∨ p % 7 = 2 ∨ p % 7 = 3 ∨
      p % 7 = 4 ∨ p % 7 = 5 ∨ p % 7 = 6 := by
    have := Nat.mod_lt p (by norm_num : 0 < 7)
    omega
  rcases hpmod with h | h | h | h | h | h | h
  · have hz := geom_zero_mod_seven h (2 * e + 1)
    have hne : 2 * e + 1 ≠ 0 := by omega
    rw [hz, if_neg hne]
    simp [h]
  · rw [geom_one_mod_seven h (2 * e + 1)]
    have hiff : (2 * e + 1) % 7 = 0 ↔ e % 7 = 3 := by omega
    rw [hiff]
    simp [h]
  · rw [geom_order_three_mod_seven (p := p) (e := e) (Or.inl h)]
    simp [h]
  · have hne : (∑ i ∈ Finset.range (2 * e + 1), p ^ i) % 7 ≠ 0 := by
      intro h0
      have hgeom : (p - 1) * (∑ i ∈ Finset.range (2 * e + 1), p ^ i) + 1 =
          p ^ (2 * e + 1) := by
        have h1 : 1 ≤ p := hp.one_lt.le
        induction (2 * e + 1) with
        | zero => simp
        | succ n ih =>
          rw [Finset.sum_range_succ, mul_add, pow_succ']
          have h2 : (p - 1) * p ^ n + p ^ n = p * p ^ n := by
            calc (p - 1) * p ^ n + p ^ n = (p - 1 + 1) * p ^ n := by ring
              _ = p * p ^ n := by rw [Nat.sub_add_cancel h1]
          omega
      have hp1 : p ^ (2 * e + 1) % 7 = 1 := by
        rw [← hgeom, Nat.add_mod, Nat.mul_mod, h0, Nat.mul_zero]
      exact pow_odd_mod_seven_ne_one (Or.inl h) e hp1
    simp [hne, h]
  · rw [geom_order_three_mod_seven (p := p) (e := e) (Or.inr h)]
    simp [h]
  · have hne : (∑ i ∈ Finset.range (2 * e + 1), p ^ i) % 7 ≠ 0 := by
      intro h0
      have hgeom : (p - 1) * (∑ i ∈ Finset.range (2 * e + 1), p ^ i) + 1 =
          p ^ (2 * e + 1) := by
        have h1 : 1 ≤ p := hp.one_lt.le
        induction (2 * e + 1) with
        | zero => simp
        | succ n ih =>
          rw [Finset.sum_range_succ, mul_add, pow_succ']
          have h2 : (p - 1) * p ^ n + p ^ n = p * p ^ n := by
            calc (p - 1) * p ^ n + p ^ n = (p - 1 + 1) * p ^ n := by ring
              _ = p * p ^ n := by rw [Nat.sub_add_cancel h1]
          omega
      have hp1 : p ^ (2 * e + 1) % 7 = 1 := by
        rw [← hgeom, Nat.add_mod, Nat.mul_mod, h0, Nat.mul_zero]
      exact pow_odd_mod_seven_ne_one (Or.inr h) e hp1
    simp [hne, h]
  · rw [geom_neg_one_mod_seven h e]
    simp [h]

lemma seven_dvd_sigma_sq_iff (m : ℕ) (hm0 : m ≠ 0) :
    (7 ∣ sigma 1 (m ^ 2)) ↔
      ∃ p ∈ m.primeFactors,
        (p % 7 = 1 ∧ m.factorization p % 7 = 3) ∨
          ((p % 7 = 2 ∨ p % 7 = 4) ∧ m.factorization p % 3 = 1) := by
  classical
  have h2 : (2 : ℕ) ≠ 0 := by norm_num
  have hm2 : m ^ 2 ≠ 0 := pow_ne_zero 2 hm0
  have hex : ∀ p ∈ m.primeFactors, (m ^ 2).factorization p = 2 * m.factorization p := by
    intro p hp
    rw [Nat.factorization_pow]
    simp
  have hfac : sigma 1 (m ^ 2) =
      ∏ p ∈ m.primeFactors, sigma 1 (p ^ (2 * m.factorization p)) := by
    rw [isMultiplicative_sigma.multiplicative_factorization _ hm2,
      Nat.prod_factorization_eq_prod_primeFactors, Nat.primeFactors_pow m h2]
    refine Finset.prod_congr rfl (fun p hp => congr_arg (sigma 1) ?_)
    rw [hex p hp]
  rw [hfac]
  have hsevenprime : Nat.Prime 7 := by norm_num
  constructor
  · intro hdvd
    have := (Nat.prime_iff.mp hsevenprime).dvd_finsetProd_iff
      (S := m.primeFactors)
      (g := fun p => sigma 1 (p ^ (2 * m.factorization p)))
    rw [this] at hdvd
    obtain ⟨p, hp, hdiv⟩ := hdvd
    exact ⟨p, hp, (seven_dvd_sigma_prime_pow (Nat.prime_of_mem_primeFactors hp)).mp hdiv⟩
  · rintro ⟨p, hp, hcond⟩
    have hdivp : 7 ∣ sigma 1 (p ^ (2 * m.factorization p)) :=
      (seven_dvd_sigma_prime_pow (p := p) (e := m.factorization p)
        (Nat.prime_of_mem_primeFactors hp)).mpr hcond
    exact dvd_trans hdivp
      (Finset.dvd_prod_of_mem (fun q => sigma 1 (q ^ (2 * m.factorization q))) hp)

lemma seven_dvd_imp_of_solution {m : ℕ} (hm : Odd m) (h7m : 7 ∣ m)
    (heq : sigma 1 (m ^ 2) = m ^ 2 + Nat.totient (m ^ 2)) :
    ∃ p ∈ m.primeFactors,
      (p % 7 = 1 ∧ m.factorization p % 7 = 3) ∨
        ((p % 7 = 2 ∨ p % 7 = 4) ∧ m.factorization p % 3 = 1) := by
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact absurd hm (by decide)
  have h7sig : 7 ∣ sigma 1 (m ^ 2) := by
    rw [heq, totient_sq, pow_two]
    exact dvd_add (dvd_mul_of_dvd_left h7m m) (dvd_mul_of_dvd_left h7m (Nat.totient m))
  exact (seven_dvd_sigma_sq_iff m hm0).mp h7sig

lemma geom_mul_sub_one_eleven {p : ℕ} (hp : 1 ≤ p) (n : ℕ) :
    (p - 1) * (∑ i ∈ Finset.range n, p ^ i) + 1 = p ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, pow_succ']
    have h1 : (p - 1) * p ^ n + p ^ n = p * p ^ n := by
      calc (p - 1) * p ^ n + p ^ n = (p - 1 + 1) * p ^ n := by ring
        _ = p * p ^ n := by rw [Nat.sub_add_cancel hp]
    omega

lemma dvd_sub_one_iff_mod_eq_one_eleven {m : ℕ} (hm : 0 < m) :
    (11 ∣ m - 1) ↔ m % 11 = 1 := by
  constructor
  · intro hd
    have h0 : (m - 1) % 11 = 0 := Nat.dvd_iff_mod_eq_zero.mp hd
    have hlt : m % 11 < 11 := Nat.mod_lt m (by norm_num)
    omega
  · intro hm1
    apply Nat.dvd_iff_mod_eq_zero.mpr
    have hlt : m % 11 < 11 := Nat.mod_lt m (by norm_num)
    omega

lemma pow_mod_period_eleven {p d n q r : ℕ} (hd : p ^ d % 11 = 1)
    (hn : n = d * q + r) : p ^ n % 11 = p ^ r % 11 := by
  rw [hn, pow_add, show p ^ (d * q) = (p ^ d) ^ q by rw [← pow_mul]]
  rw [Nat.mul_mod, Nat.pow_mod, hd]
  simp

lemma geom_zero_mod_eleven {p : ℕ} (hp : p % 11 = 0) (n : ℕ) :
    (∑ i ∈ Finset.range n, p ^ i) % 11 = if n = 0 then 0 else 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih, if_neg (Nat.succ_ne_zero n)]
    by_cases hn : n = 0
    · subst n
      simp
    · have hpow : p ^ n % 11 = 0 := by
        rw [Nat.pow_mod, hp]
        have hnpos : 0 < n := Nat.pos_of_ne_zero hn
        simp [hnpos.ne']
      rw [if_neg hn, hpow, Nat.add_zero]

lemma geom_one_mod_eleven {p : ℕ} (hp : p % 11 = 1) (n : ℕ) :
    (∑ i ∈ Finset.range n, p ^ i) % 11 = n % 11 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih, Nat.pow_mod, hp]
    simp only [one_pow]
    omega

lemma pow_two_mod_eleven_neg_one {p : ℕ} (hp : p % 11 = 10) : p ^ 2 % 11 = 1 := by
  rw [pow_two, Nat.mul_mod, hp]

lemma pow_even_mod_eleven_neg_one {p : ℕ} (hp : p % 11 = 10) (k : ℕ) :
    p ^ (2 * k) % 11 = 1 := by
  rw [pow_mul, Nat.pow_mod, pow_two_mod_eleven_neg_one hp, one_pow,
    Nat.mod_eq_of_lt (by norm_num)]

lemma pow_odd_mod_eleven_neg_one {p : ℕ} (hp : p % 11 = 10) (k : ℕ) :
    p ^ (2 * k + 1) % 11 = 10 := by
  rw [show 2 * k + 1 = 1 + 2 * k by ring, pow_add, pow_one, Nat.mul_mod, hp,
    pow_even_mod_eleven_neg_one hp]

lemma geom_neg_one_mod_eleven {p : ℕ} (hp : p % 11 = 10) (e : ℕ) :
    (∑ i ∈ Finset.range (2 * e + 1), p ^ i) % 11 = 1 := by
  induction e with
  | zero => simp
  | succ e ih =>
    have hsplit : (∑ i ∈ Finset.range (2 * (e + 1) + 1), p ^ i) =
        (∑ i ∈ Finset.range (2 * e + 1), p ^ i) +
          p ^ (2 * e + 1) + p ^ (2 * e + 2) := by
      rw [show 2 * (e + 1) + 1 = 2 * e + 1 + 1 + 1 by ring,
        Finset.sum_range_succ, Finset.sum_range_succ, add_assoc]
    have h1 := ih
    have h2 := pow_odd_mod_eleven_neg_one hp e
    have h3' : p ^ (2 * e + 2) % 11 = 1 := by
      simpa [show 2 * (e + 1) = 2 * e + 2 by ring] using pow_even_mod_eleven_neg_one hp (e + 1)
    rw [hsplit]
    omega

lemma eleven_dvd_sum_iff_pow_mod {p e : ℕ} (hp1 : 1 ≤ p) (hne : p % 11 ≠ 1) :
    (11 ∣ (∑ i ∈ Finset.range (2 * e + 1), p ^ i)) ↔ p ^ (2 * e + 1) % 11 = 1 := by
  have hgeom := geom_mul_sub_one_eleven hp1 (2 * e + 1)
  have hpos : 1 ≤ p ^ (2 * e + 1) := Nat.one_le_pow _ _ (by omega)
  have hsub : p ^ (2 * e + 1) - 1 = (p - 1) * (∑ i ∈ Finset.range (2 * e + 1), p ^ i) := by
    omega
  have hnot : ¬ 11 ∣ p - 1 := by
    intro hd
    have h0 : (p - 1) % 11 = 0 := Nat.dvd_iff_mod_eq_zero.mp hd
    have hlt : p % 11 < 11 := Nat.mod_lt p (by norm_num : 0 < 11)
    omega
  constructor
  · intro h
    have hd : 11 ∣ p ^ (2 * e + 1) - 1 := by
      rw [hsub]
      exact dvd_mul_of_dvd_right h (p - 1)
    exact (dvd_sub_one_iff_mod_eq_one_eleven (by omega : 0 < p ^ (2 * e + 1))).mp hd
  · intro hm
    have hd : 11 ∣ p ^ (2 * e + 1) - 1 :=
      (dvd_sub_one_iff_mod_eq_one_eleven (by omega : 0 < p ^ (2 * e + 1))).mpr hm
    rw [hsub] at hd
    have hprime : Nat.Prime 11 := by norm_num
    rcases (Nat.prime_iff.mp hprime).dvd_mul.mp hd with h | h
    · exact absurd h hnot
    · exact h

lemma geom_order_five_mod_eleven {p e : ℕ}
    (hp : p % 11 = 3 ∨ p % 11 = 4 ∨ p % 11 = 5 ∨ p % 11 = 9) :
    (∑ i ∈ Finset.range (2 * e + 1), p ^ i) % 11 = 0 ↔ e % 5 = 2 := by
  have hp1 : 1 ≤ p := by
    rcases hp with h | h | h | h <;> omega
  have hne : p % 11 ≠ 1 := by
    rcases hp with h | h | h | h <;> omega
  rw [← Nat.dvd_iff_mod_eq_zero, eleven_dvd_sum_iff_pow_mod hp1 hne]
  have h5 : p ^ 5 % 11 = 1 := by
    rcases hp with h | h | h | h <;> rw [Nat.pow_mod, h] <;> norm_num
  have hdecomp : 2 * e + 1 = 5 * (2 * (e / 5)) + (2 * (e % 5) + 1) := by
    have := Nat.div_add_mod e 5
    omega
  rw [pow_mod_period_eleven h5 hdecomp]
  rcases hp with h | h | h | h
  · have hb : p ^ (2 * (e % 5) + 1) % 11 = 3 ^ (2 * (e % 5) + 1) % 11 := by
      rw [Nat.pow_mod, h]
    rw [hb]
    set r := e % 5
    have hr : r < 5 := Nat.mod_lt e (by norm_num)
    interval_cases r <;> norm_num
  · have hb : p ^ (2 * (e % 5) + 1) % 11 = 4 ^ (2 * (e % 5) + 1) % 11 := by
      rw [Nat.pow_mod, h]
    rw [hb]
    set r := e % 5
    have hr : r < 5 := Nat.mod_lt e (by norm_num)
    interval_cases r <;> norm_num
  · have hb : p ^ (2 * (e % 5) + 1) % 11 = 5 ^ (2 * (e % 5) + 1) % 11 := by
      rw [Nat.pow_mod, h]
    rw [hb]
    set r := e % 5
    have hr : r < 5 := Nat.mod_lt e (by norm_num)
    interval_cases r <;> norm_num
  · have hb : p ^ (2 * (e % 5) + 1) % 11 = 9 ^ (2 * (e % 5) + 1) % 11 := by
      rw [Nat.pow_mod, h]
    rw [hb]
    set r := e % 5
    have hr : r < 5 := Nat.mod_lt e (by norm_num)
    interval_cases r <;> norm_num

lemma geom_order_ten_mod_eleven {p e : ℕ}
    (hp : p % 11 = 2 ∨ p % 11 = 6 ∨ p % 11 = 7 ∨ p % 11 = 8) :
    (∑ i ∈ Finset.range (2 * e + 1), p ^ i) % 11 ≠ 0 := by
  have hp1 : 1 ≤ p := by
    rcases hp with h | h | h | h <;> omega
  have hne : p % 11 ≠ 1 := by
    rcases hp with h | h | h | h <;> omega
  intro hsum0
  have hdvd : 11 ∣ (∑ i ∈ Finset.range (2 * e + 1), p ^ i) :=
    Nat.dvd_iff_mod_eq_zero.mpr hsum0
  have hpow := (eleven_dvd_sum_iff_pow_mod hp1 hne).mp hdvd
  have h10 : p ^ 10 % 11 = 1 := by
    rcases hp with h | h | h | h <;> rw [Nat.pow_mod, h] <;> norm_num
  have hdecomp : 2 * e + 1 = 10 * (e / 5) + (2 * (e % 5) + 1) := by
    have := Nat.div_add_mod e 5
    omega
  rw [pow_mod_period_eleven h10 hdecomp] at hpow
  rcases hp with h | h | h | h
  · have hb : p ^ (2 * (e % 5) + 1) % 11 = 2 ^ (2 * (e % 5) + 1) % 11 := by
      rw [Nat.pow_mod, h]
    rw [hb] at hpow
    set r := e % 5
    have hr : r < 5 := Nat.mod_lt e (by norm_num)
    interval_cases r <;> norm_num at hpow
  · have hb : p ^ (2 * (e % 5) + 1) % 11 = 6 ^ (2 * (e % 5) + 1) % 11 := by
      rw [Nat.pow_mod, h]
    rw [hb] at hpow
    set r := e % 5
    have hr : r < 5 := Nat.mod_lt e (by norm_num)
    interval_cases r <;> norm_num at hpow
  · have hb : p ^ (2 * (e % 5) + 1) % 11 = 7 ^ (2 * (e % 5) + 1) % 11 := by
      rw [Nat.pow_mod, h]
    rw [hb] at hpow
    set r := e % 5
    have hr : r < 5 := Nat.mod_lt e (by norm_num)
    interval_cases r <;> norm_num at hpow
  · have hb : p ^ (2 * (e % 5) + 1) % 11 = 8 ^ (2 * (e % 5) + 1) % 11 := by
      rw [Nat.pow_mod, h]
    rw [hb] at hpow
    set r := e % 5
    have hr : r < 5 := Nat.mod_lt e (by norm_num)
    interval_cases r <;> norm_num at hpow

lemma eleven_dvd_sigma_prime_pow {p e : ℕ} (hp : p.Prime) :
    11 ∣ sigma 1 (p ^ (2 * e)) ↔
      (p % 11 = 1 ∧ e % 11 = 5) ∨
        ((p % 11 = 3 ∨ p % 11 = 4 ∨ p % 11 = 5 ∨ p % 11 = 9) ∧ e % 5 = 2) := by
  rw [sigma_one_apply_prime_pow hp, Nat.dvd_iff_mod_eq_zero]
  have hpmod : p % 11 = 0 ∨ p % 11 = 1 ∨ p % 11 = 2 ∨ p % 11 = 3 ∨
      p % 11 = 4 ∨ p % 11 = 5 ∨ p % 11 = 6 ∨ p % 11 = 7 ∨
      p % 11 = 8 ∨ p % 11 = 9 ∨ p % 11 = 10 := by
    have := Nat.mod_lt p (by norm_num : 0 < 11)
    omega
  rcases hpmod with h | h | h | h | h | h | h | h | h | h | h
  · have hz := geom_zero_mod_eleven h (2 * e + 1)
    have hne : 2 * e + 1 ≠ 0 := by omega
    rw [hz, if_neg hne]
    simp [h]
  · rw [geom_one_mod_eleven h (2 * e + 1)]
    have hiff : (2 * e + 1) % 11 = 0 ↔ e % 11 = 5 := by omega
    rw [hiff]
    simp [h]
  · have hz := geom_order_ten_mod_eleven (p := p) (e := e) (Or.inl h)
    simp [h, hz]
  · rw [geom_order_five_mod_eleven (p := p) (e := e) (Or.inl h)]
    simp [h]
  · rw [geom_order_five_mod_eleven (p := p) (e := e) (Or.inr (Or.inl h))]
    simp [h]
  · rw [geom_order_five_mod_eleven (p := p) (e := e) (Or.inr (Or.inr (Or.inl h)))]
    simp [h]
  · have hz := geom_order_ten_mod_eleven (p := p) (e := e) (Or.inr (Or.inl h))
    simp [h, hz]
  · have hz := geom_order_ten_mod_eleven (p := p) (e := e) (Or.inr (Or.inr (Or.inl h)))
    simp [h, hz]
  · have hz := geom_order_ten_mod_eleven (p := p) (e := e) (Or.inr (Or.inr (Or.inr h)))
    simp [h, hz]
  · rw [geom_order_five_mod_eleven (p := p) (e := e) (Or.inr (Or.inr (Or.inr h)))]
    simp [h]
  · have hz := geom_neg_one_mod_eleven h e
    simp [h, hz]

lemma eleven_dvd_sigma_sq_iff (m : ℕ) (hm0 : m ≠ 0) :
    (11 ∣ sigma 1 (m ^ 2)) ↔
      ∃ p ∈ m.primeFactors,
        (p % 11 = 1 ∧ m.factorization p % 11 = 5) ∨
          ((p % 11 = 3 ∨ p % 11 = 4 ∨ p % 11 = 5 ∨ p % 11 = 9) ∧
            m.factorization p % 5 = 2) := by
  classical
  have h2 : (2 : ℕ) ≠ 0 := by norm_num
  have hm2 : m ^ 2 ≠ 0 := pow_ne_zero 2 hm0
  have hex : ∀ p ∈ m.primeFactors, (m ^ 2).factorization p = 2 * m.factorization p := by
    intro p hp
    rw [Nat.factorization_pow]
    simp
  have hfac : sigma 1 (m ^ 2) =
      ∏ p ∈ m.primeFactors, sigma 1 (p ^ (2 * m.factorization p)) := by
    rw [isMultiplicative_sigma.multiplicative_factorization _ hm2,
      Nat.prod_factorization_eq_prod_primeFactors, Nat.primeFactors_pow m h2]
    refine Finset.prod_congr rfl (fun p hp => congr_arg (sigma 1) ?_)
    rw [hex p hp]
  rw [hfac]
  have helevenprime : Nat.Prime 11 := by norm_num
  constructor
  · intro hdvd
    have := (Nat.prime_iff.mp helevenprime).dvd_finsetProd_iff
      (S := m.primeFactors)
      (g := fun p => sigma 1 (p ^ (2 * m.factorization p)))
    rw [this] at hdvd
    obtain ⟨p, hp, hdiv⟩ := hdvd
    exact ⟨p, hp, (eleven_dvd_sigma_prime_pow (Nat.prime_of_mem_primeFactors hp)).mp hdiv⟩
  · rintro ⟨p, hp, hcond⟩
    have hdivp : 11 ∣ sigma 1 (p ^ (2 * m.factorization p)) :=
      (eleven_dvd_sigma_prime_pow (p := p) (e := m.factorization p)
        (Nat.prime_of_mem_primeFactors hp)).mpr hcond
    exact dvd_trans hdivp
      (Finset.dvd_prod_of_mem (fun q => sigma 1 (q ^ (2 * m.factorization q))) hp)

lemma eleven_dvd_imp_of_solution {m : ℕ} (hm : Odd m) (h11m : 11 ∣ m)
    (heq : sigma 1 (m ^ 2) = m ^ 2 + Nat.totient (m ^ 2)) :
    ∃ p ∈ m.primeFactors,
      (p % 11 = 1 ∧ m.factorization p % 11 = 5) ∨
        ((p % 11 = 3 ∨ p % 11 = 4 ∨ p % 11 = 5 ∨ p % 11 = 9) ∧
          m.factorization p % 5 = 2) := by
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact absurd hm (by decide)
  have h11sig : 11 ∣ sigma 1 (m ^ 2) := by
    rw [heq, totient_sq, pow_two]
    exact dvd_add (dvd_mul_of_dvd_left h11m m) (dvd_mul_of_dvd_left h11m (Nat.totient m))
  exact (eleven_dvd_sigma_sq_iff m hm0).mp h11sig

lemma geom_mul_sub_one_thirteen {p : ℕ} (hp : 1 ≤ p) (n : ℕ) :
    (p - 1) * (∑ i ∈ Finset.range n, p ^ i) + 1 = p ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, pow_succ']
    have h1 : (p - 1) * p ^ n + p ^ n = p * p ^ n := by
      calc (p - 1) * p ^ n + p ^ n = (p - 1 + 1) * p ^ n := by ring
        _ = p * p ^ n := by rw [Nat.sub_add_cancel hp]
    omega

lemma dvd_sub_one_iff_mod_eq_one_thirteen {m : ℕ} (hm : 0 < m) :
    (13 ∣ m - 1) ↔ m % 13 = 1 := by
  constructor
  · intro hd
    have h0 : (m - 1) % 13 = 0 := Nat.dvd_iff_mod_eq_zero.mp hd
    have hlt : m % 13 < 13 := Nat.mod_lt m (by norm_num)
    omega
  · intro hm1
    apply Nat.dvd_iff_mod_eq_zero.mpr
    have hlt : m % 13 < 13 := Nat.mod_lt m (by norm_num)
    omega

lemma pow_mod_period_thirteen {p d n q r : ℕ} (hd : p ^ d % 13 = 1)
    (hn : n = d * q + r) : p ^ n % 13 = p ^ r % 13 := by
  rw [hn, pow_add, show p ^ (d * q) = (p ^ d) ^ q by rw [← pow_mul]]
  rw [Nat.mul_mod, Nat.pow_mod, hd]
  simp

lemma geom_zero_mod_thirteen {p : ℕ} (hp : p % 13 = 0) (n : ℕ) :
    (∑ i ∈ Finset.range n, p ^ i) % 13 = if n = 0 then 0 else 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih, if_neg (Nat.succ_ne_zero n)]
    by_cases hn : n = 0
    · subst n
      simp
    · have hpow : p ^ n % 13 = 0 := by
        rw [Nat.pow_mod, hp]
        have hnpos : 0 < n := Nat.pos_of_ne_zero hn
        simp [hnpos.ne']
      rw [if_neg hn, hpow, Nat.add_zero]

lemma geom_one_mod_thirteen {p : ℕ} (hp : p % 13 = 1) (n : ℕ) :
    (∑ i ∈ Finset.range n, p ^ i) % 13 = n % 13 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih, Nat.pow_mod, hp]
    simp only [one_pow]
    omega

lemma thirteen_dvd_sum_iff_pow_mod {p e : ℕ} (hp1 : 1 ≤ p) (hne : p % 13 ≠ 1) :
    (13 ∣ (∑ i ∈ Finset.range (2 * e + 1), p ^ i)) ↔ p ^ (2 * e + 1) % 13 = 1 := by
  have hgeom := geom_mul_sub_one_thirteen hp1 (2 * e + 1)
  have hpos : 1 ≤ p ^ (2 * e + 1) := Nat.one_le_pow _ _ (by omega)
  have hsub : p ^ (2 * e + 1) - 1 = (p - 1) * (∑ i ∈ Finset.range (2 * e + 1), p ^ i) := by
    omega
  have hnot : ¬ 13 ∣ p - 1 := by
    intro hd
    have h0 : (p - 1) % 13 = 0 := Nat.dvd_iff_mod_eq_zero.mp hd
    have hlt : p % 13 < 13 := Nat.mod_lt p (by norm_num : 0 < 13)
    omega
  constructor
  · intro h
    have hd : 13 ∣ p ^ (2 * e + 1) - 1 := by
      rw [hsub]
      exact dvd_mul_of_dvd_right h (p - 1)
    exact (dvd_sub_one_iff_mod_eq_one_thirteen (by omega : 0 < p ^ (2 * e + 1))).mp hd
  · intro hm
    have hd : 13 ∣ p ^ (2 * e + 1) - 1 :=
      (dvd_sub_one_iff_mod_eq_one_thirteen (by omega : 0 < p ^ (2 * e + 1))).mpr hm
    rw [hsub] at hd
    have hprime : Nat.Prime 13 := by norm_num
    rcases (Nat.prime_iff.mp hprime).dvd_mul.mp hd with h | h
    · exact absurd h hnot
    · exact h

lemma small_order_three_mod_thirteen (a r : ℕ) (ha : a = 3 ∨ a = 9) (hr : r < 3) :
    a ^ (2 * r + 1) % 13 = 1 ↔ r = 1 := by
  rcases ha with rfl | rfl <;> interval_cases r <;> norm_num

lemma geom_order_three_mod_thirteen {p e : ℕ} (hp : p % 13 = 3 ∨ p % 13 = 9) :
    (∑ i ∈ Finset.range (2 * e + 1), p ^ i) % 13 = 0 ↔ e % 3 = 1 := by
  have hp1 : 1 ≤ p := by rcases hp with h | h <;> omega
  have hne : p % 13 ≠ 1 := by rcases hp with h | h <;> omega
  rw [← Nat.dvd_iff_mod_eq_zero, thirteen_dvd_sum_iff_pow_mod hp1 hne]
  have h3 : p ^ 3 % 13 = 1 := by
    rcases hp with h | h <;> rw [Nat.pow_mod, h] <;> norm_num
  have hdecomp : 2 * e + 1 = 3 * (2 * (e / 3)) + (2 * (e % 3) + 1) := by
    have := Nat.div_add_mod e 3
    omega
  rw [pow_mod_period_thirteen h3 hdecomp]
  have hb : p ^ (2 * (e % 3) + 1) % 13 =
      (p % 13) ^ (2 * (e % 3) + 1) % 13 := by rw [Nat.pow_mod]
  rw [hb]
  rcases hp with h | h
  · rw [h]
    exact small_order_three_mod_thirteen 3 (e % 3) (Or.inl rfl) (Nat.mod_lt e (by norm_num))
  · rw [h]
    exact small_order_three_mod_thirteen 9 (e % 3) (Or.inr rfl) (Nat.mod_lt e (by norm_num))

lemma small_odd_mod_thirteen (a r : ℕ)
    (ha : a = 2 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 8 ∨ a = 10 ∨ a = 11 ∨ a = 12)
    (hr : r < 6) : a ^ (2 * r + 1) % 13 ≠ 1 := by
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> interval_cases r <;> norm_num

lemma geom_even_order_mod_thirteen {p e : ℕ}
    (hp : p % 13 = 2 ∨ p % 13 = 4 ∨ p % 13 = 5 ∨ p % 13 = 6 ∨ p % 13 = 7 ∨
      p % 13 = 8 ∨ p % 13 = 10 ∨ p % 13 = 11 ∨ p % 13 = 12) :
    (∑ i ∈ Finset.range (2 * e + 1), p ^ i) % 13 ≠ 0 := by
  have hp1 : 1 ≤ p := by
    rcases hp with h | h | h | h | h | h | h | h | h <;> omega
  have hne : p % 13 ≠ 1 := by
    rcases hp with h | h | h | h | h | h | h | h | h <;> omega
  intro hsum0
  have hdvd : 13 ∣ (∑ i ∈ Finset.range (2 * e + 1), p ^ i) :=
    Nat.dvd_iff_mod_eq_zero.mpr hsum0
  have hpow := (thirteen_dvd_sum_iff_pow_mod hp1 hne).mp hdvd
  have h12 : p ^ 12 % 13 = 1 := by
    rcases hp with h | h | h | h | h | h | h | h | h <;> rw [Nat.pow_mod, h] <;> norm_num
  have hdecomp : 2 * e + 1 = 12 * (e / 6) + (2 * (e % 6) + 1) := by
    have := Nat.div_add_mod e 6
    omega
  rw [pow_mod_period_thirteen h12 hdecomp] at hpow
  have hb : p ^ (2 * (e % 6) + 1) % 13 =
      (p % 13) ^ (2 * (e % 6) + 1) % 13 := by rw [Nat.pow_mod]
  rw [hb] at hpow
  have hsmall : (p % 13) ^ (2 * (e % 6) + 1) % 13 ≠ 1 := by
    apply small_odd_mod_thirteen (p % 13) (e % 6)
    · rcases hp with h | h | h | h | h | h | h | h | h <;> simp [h]
    · exact Nat.mod_lt e (by norm_num)
  exact hsmall hpow

lemma thirteen_dvd_sigma_prime_pow {p e : ℕ} (hp : p.Prime) :
    13 ∣ sigma 1 (p ^ (2 * e)) ↔
      (p % 13 = 1 ∧ e % 13 = 6) ∨
        ((p % 13 = 3 ∨ p % 13 = 9) ∧ e % 3 = 1) := by
  rw [sigma_one_apply_prime_pow hp, Nat.dvd_iff_mod_eq_zero]
  have hpmod : p % 13 = 0 ∨ p % 13 = 1 ∨ p % 13 = 2 ∨ p % 13 = 3 ∨
      p % 13 = 4 ∨ p % 13 = 5 ∨ p % 13 = 6 ∨ p % 13 = 7 ∨
      p % 13 = 8 ∨ p % 13 = 9 ∨ p % 13 = 10 ∨ p % 13 = 11 ∨
      p % 13 = 12 := by
    have := Nat.mod_lt p (by norm_num : 0 < 13)
    omega
  rcases hpmod with h | h | h | h | h | h | h | h | h | h | h | h | h
  · have hz := geom_zero_mod_thirteen h (2 * e + 1)
    have hne : 2 * e + 1 ≠ 0 := by omega
    rw [hz, if_neg hne]
    simp [h]
  · rw [geom_one_mod_thirteen h (2 * e + 1)]
    have hiff : (2 * e + 1) % 13 = 0 ↔ e % 13 = 6 := by omega
    rw [hiff]
    simp [h]
  · have hz := geom_even_order_mod_thirteen (p := p) (e := e) (Or.inl h)
    simp [h, hz]
  · rw [geom_order_three_mod_thirteen (p := p) (e := e) (Or.inl h)]
    simp [h]
  · have hz := geom_even_order_mod_thirteen (p := p) (e := e) (Or.inr (Or.inl h))
    simp [h, hz]
  · have hz := geom_even_order_mod_thirteen (p := p) (e := e) (Or.inr (Or.inr (Or.inl h)))
    simp [h, hz]
  · have hz := geom_even_order_mod_thirteen (p := p) (e := e) (Or.inr (Or.inr (Or.inr (Or.inl h))))
    simp [h, hz]
  · have hz := geom_even_order_mod_thirteen (p := p) (e := e) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    simp [h, hz]
  · have hz := geom_even_order_mod_thirteen (p := p) (e := e) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
    simp [h, hz]
  · rw [geom_order_three_mod_thirteen (p := p) (e := e) (Or.inr h)]
    simp [h]
  · have hz := geom_even_order_mod_thirteen (p := p) (e := e) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
    simp [h, hz]
  · have hz := geom_even_order_mod_thirteen (p := p) (e := e) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
    simp [h, hz]
  · have hz := geom_even_order_mod_thirteen (p := p) (e := e) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))))
    simp [h, hz]

lemma thirteen_dvd_sigma_sq_iff (m : ℕ) (hm0 : m ≠ 0) :
    (13 ∣ sigma 1 (m ^ 2)) ↔
      ∃ p ∈ m.primeFactors,
        (p % 13 = 1 ∧ m.factorization p % 13 = 6) ∨
          ((p % 13 = 3 ∨ p % 13 = 9) ∧ m.factorization p % 3 = 1) := by
  classical
  have h2 : (2 : ℕ) ≠ 0 := by norm_num
  have hm2 : m ^ 2 ≠ 0 := pow_ne_zero 2 hm0
  have hex : ∀ p ∈ m.primeFactors, (m ^ 2).factorization p = 2 * m.factorization p := by
    intro p hp
    rw [Nat.factorization_pow]
    simp
  have hfac : sigma 1 (m ^ 2) =
      ∏ p ∈ m.primeFactors, sigma 1 (p ^ (2 * m.factorization p)) := by
    rw [isMultiplicative_sigma.multiplicative_factorization _ hm2,
      Nat.prod_factorization_eq_prod_primeFactors, Nat.primeFactors_pow m h2]
    refine Finset.prod_congr rfl (fun p hp => congr_arg (sigma 1) ?_)
    rw [hex p hp]
  rw [hfac]
  have hthirteenprime : Nat.Prime 13 := by norm_num
  constructor
  · intro hdvd
    have := (Nat.prime_iff.mp hthirteenprime).dvd_finsetProd_iff
      (S := m.primeFactors)
      (g := fun p => sigma 1 (p ^ (2 * m.factorization p)))
    rw [this] at hdvd
    obtain ⟨p, hp, hdiv⟩ := hdvd
    exact ⟨p, hp, (thirteen_dvd_sigma_prime_pow (Nat.prime_of_mem_primeFactors hp)).mp hdiv⟩
  · rintro ⟨p, hp, hcond⟩
    have hdivp : 13 ∣ sigma 1 (p ^ (2 * m.factorization p)) :=
      (thirteen_dvd_sigma_prime_pow (p := p) (e := m.factorization p)
        (Nat.prime_of_mem_primeFactors hp)).mpr hcond
    exact dvd_trans hdivp
      (Finset.dvd_prod_of_mem (fun q => sigma 1 (q ^ (2 * m.factorization q))) hp)

lemma thirteen_dvd_imp_of_solution {m : ℕ} (hm : Odd m) (h13m : 13 ∣ m)
    (heq : sigma 1 (m ^ 2) = m ^ 2 + Nat.totient (m ^ 2)) :
    ∃ p ∈ m.primeFactors,
      (p % 13 = 1 ∧ m.factorization p % 13 = 6) ∨
        ((p % 13 = 3 ∨ p % 13 = 9) ∧ m.factorization p % 3 = 1) := by
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact absurd hm (by decide)
  have h13sig : 13 ∣ sigma 1 (m ^ 2) := by
    rw [heq, totient_sq, pow_two]
    exact dvd_add (dvd_mul_of_dvd_left h13m m) (dvd_mul_of_dvd_left h13m (Nat.totient m))
  exact (thirteen_dvd_sigma_sq_iff m hm0).mp h13sig

lemma geom_mul_sub_one_seventeen {p : ℕ} (hp : 1 ≤ p) (n : ℕ) :
    (p - 1) * (∑ i ∈ Finset.range n, p ^ i) + 1 = p ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, pow_succ']
    have h1 : (p - 1) * p ^ n + p ^ n = p * p ^ n := by
      calc (p - 1) * p ^ n + p ^ n = (p - 1 + 1) * p ^ n := by ring
        _ = p * p ^ n := by rw [Nat.sub_add_cancel hp]
    omega

lemma dvd_sub_one_iff_mod_eq_one_seventeen {m : ℕ} (hm : 0 < m) :
    (17 ∣ m - 1) ↔ m % 17 = 1 := by
  constructor
  · intro hd
    have h0 : (m - 1) % 17 = 0 := Nat.dvd_iff_mod_eq_zero.mp hd
    have hlt : m % 17 < 17 := Nat.mod_lt m (by norm_num)
    omega
  · intro hm1
    apply Nat.dvd_iff_mod_eq_zero.mpr
    have hlt : m % 17 < 17 := Nat.mod_lt m (by norm_num)
    omega

lemma pow_mod_period_seventeen {p d n q r : ℕ} (hd : p ^ d % 17 = 1)
    (hn : n = d * q + r) : p ^ n % 17 = p ^ r % 17 := by
  rw [hn, pow_add, show p ^ (d * q) = (p ^ d) ^ q by rw [← pow_mul]]
  rw [Nat.mul_mod, Nat.pow_mod, hd]
  simp

lemma geom_zero_mod_seventeen {p : ℕ} (hp : p % 17 = 0) (n : ℕ) :
    (∑ i ∈ Finset.range n, p ^ i) % 17 = if n = 0 then 0 else 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih, if_neg (Nat.succ_ne_zero n)]
    by_cases hn : n = 0
    · subst n
      simp
    · have hpow : p ^ n % 17 = 0 := by
        rw [Nat.pow_mod, hp]
        have hnpos : 0 < n := Nat.pos_of_ne_zero hn
        simp [hnpos.ne']
      rw [if_neg hn, hpow, Nat.add_zero]

lemma geom_one_mod_seventeen {p : ℕ} (hp : p % 17 = 1) (n : ℕ) :
    (∑ i ∈ Finset.range n, p ^ i) % 17 = n % 17 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih, Nat.pow_mod, hp]
    simp only [one_pow]
    omega

lemma seventeen_dvd_sum_iff_pow_mod {p e : ℕ} (hp1 : 1 ≤ p) (hne : p % 17 ≠ 1) :
    (17 ∣ (∑ i ∈ Finset.range (2 * e + 1), p ^ i)) ↔ p ^ (2 * e + 1) % 17 = 1 := by
  have hgeom := geom_mul_sub_one_seventeen hp1 (2 * e + 1)
  have hpos : 1 ≤ p ^ (2 * e + 1) := Nat.one_le_pow _ _ (by omega)
  have hsub : p ^ (2 * e + 1) - 1 = (p - 1) * (∑ i ∈ Finset.range (2 * e + 1), p ^ i) := by
    omega
  have hnot : ¬ 17 ∣ p - 1 := by
    intro hd
    have h0 : (p - 1) % 17 = 0 := Nat.dvd_iff_mod_eq_zero.mp hd
    have hlt : p % 17 < 17 := Nat.mod_lt p (by norm_num : 0 < 17)
    omega
  constructor
  · intro h
    have hd : 17 ∣ p ^ (2 * e + 1) - 1 := by
      rw [hsub]
      exact dvd_mul_of_dvd_right h (p - 1)
    exact (dvd_sub_one_iff_mod_eq_one_seventeen (by omega : 0 < p ^ (2 * e + 1))).mp hd
  · intro hm
    have hd : 17 ∣ p ^ (2 * e + 1) - 1 :=
      (dvd_sub_one_iff_mod_eq_one_seventeen (by omega : 0 < p ^ (2 * e + 1))).mpr hm
    rw [hsub] at hd
    have hprime : Nat.Prime 17 := by norm_num
    rcases (Nat.prime_iff.mp hprime).dvd_mul.mp hd with h | h
    · exact absurd h hnot
    · exact h

lemma small_odd_mod_seventeen (a r : ℕ) (ha : 2 ≤ a ∧ a ≤ 16) (hr : r < 8) :
    a ^ (2 * r + 1) % 17 ≠ 1 := by
  have ha2 : 2 ≤ a := ha.1
  have ha16 : a ≤ 16 := ha.2
  interval_cases a <;> interval_cases r <;> norm_num

lemma geom_non_one_mod_seventeen {p e : ℕ}
    (hp : 2 ≤ p % 17 ∧ p % 17 ≤ 16) :
    (∑ i ∈ Finset.range (2 * e + 1), p ^ i) % 17 ≠ 0 := by
  have hp1 : 1 ≤ p := by
    by_contra h
    have hp0 : p = 0 := by omega
    subst hp0
    simp at hp
  have hne : p % 17 ≠ 1 := by
    have := hp.1
    omega
  intro hsum0
  have hdvd : 17 ∣ (∑ i ∈ Finset.range (2 * e + 1), p ^ i) :=
    Nat.dvd_iff_mod_eq_zero.mpr hsum0
  have hpow := (seventeen_dvd_sum_iff_pow_mod hp1 hne).mp hdvd
  have ha16 : (p % 17) ^ 16 % 17 = 1 := by
    have hmod := hp
    have ha2 : 2 ≤ p % 17 := hmod.1
    have ha16le : p % 17 ≤ 16 := hmod.2
    interval_cases p % 17 <;> norm_num
  have h16 : p ^ 16 % 17 = 1 := by
    rw [Nat.pow_mod, ha16]
  have hdecomp : 2 * e + 1 = 16 * (e / 8) + (2 * (e % 8) + 1) := by
    have := Nat.div_add_mod e 8
    omega
  rw [pow_mod_period_seventeen h16 hdecomp] at hpow
  have hb : p ^ (2 * (e % 8) + 1) % 17 =
      (p % 17) ^ (2 * (e % 8) + 1) % 17 := by rw [Nat.pow_mod]
  rw [hb] at hpow
  have hsmall : (p % 17) ^ (2 * (e % 8) + 1) % 17 ≠ 1 :=
    small_odd_mod_seventeen (p % 17) (e % 8) hp (Nat.mod_lt e (by norm_num))
  exact hsmall hpow

lemma seventeen_dvd_sigma_prime_pow {p e : ℕ} (hp : p.Prime) :
    17 ∣ sigma 1 (p ^ (2 * e)) ↔ (p % 17 = 1 ∧ e % 17 = 8) := by
  rw [sigma_one_apply_prime_pow hp, Nat.dvd_iff_mod_eq_zero]
  have hpmod : p % 17 = 0 ∨ p % 17 = 1 ∨ (2 ≤ p % 17 ∧ p % 17 ≤ 16) := by
    have := Nat.mod_lt p (by norm_num : 0 < 17)
    omega
  rcases hpmod with h | h | hrest
  · have hz := geom_zero_mod_seventeen h (2 * e + 1)
    have hne : 2 * e + 1 ≠ 0 := by omega
    rw [hz, if_neg hne]
    simp [h]
  · rw [geom_one_mod_seventeen h (2 * e + 1)]
    have hiff : (2 * e + 1) % 17 = 0 ↔ e % 17 = 8 := by omega
    rw [hiff]
    simp [h]
  · have hz := geom_non_one_mod_seventeen (p := p) (e := e) hrest
    have hne1 : p % 17 ≠ 1 := by omega
    simp [hz, hne1]

lemma seventeen_dvd_sigma_sq_iff (m : ℕ) (hm0 : m ≠ 0) :
    (17 ∣ sigma 1 (m ^ 2)) ↔
      ∃ p ∈ m.primeFactors, p % 17 = 1 ∧ m.factorization p % 17 = 8 := by
  classical
  have h2 : (2 : ℕ) ≠ 0 := by norm_num
  have hm2 : m ^ 2 ≠ 0 := pow_ne_zero 2 hm0
  have hex : ∀ p ∈ m.primeFactors, (m ^ 2).factorization p = 2 * m.factorization p := by
    intro p hp
    rw [Nat.factorization_pow]
    simp
  have hfac : sigma 1 (m ^ 2) =
      ∏ p ∈ m.primeFactors, sigma 1 (p ^ (2 * m.factorization p)) := by
    rw [isMultiplicative_sigma.multiplicative_factorization _ hm2,
      Nat.prod_factorization_eq_prod_primeFactors, Nat.primeFactors_pow m h2]
    refine Finset.prod_congr rfl (fun p hp => congr_arg (sigma 1) ?_)
    rw [hex p hp]
  rw [hfac]
  have hseventeenprime : Nat.Prime 17 := by norm_num
  constructor
  · intro hdvd
    have := (Nat.prime_iff.mp hseventeenprime).dvd_finsetProd_iff
      (S := m.primeFactors)
      (g := fun p => sigma 1 (p ^ (2 * m.factorization p)))
    rw [this] at hdvd
    obtain ⟨p, hp, hdiv⟩ := hdvd
    exact ⟨p, hp, (seventeen_dvd_sigma_prime_pow (Nat.prime_of_mem_primeFactors hp)).mp hdiv⟩
  · rintro ⟨p, hp, hcond⟩
    have hdivp : 17 ∣ sigma 1 (p ^ (2 * m.factorization p)) :=
      (seventeen_dvd_sigma_prime_pow (p := p) (e := m.factorization p)
        (Nat.prime_of_mem_primeFactors hp)).mpr hcond
    exact dvd_trans hdivp
      (Finset.dvd_prod_of_mem (fun q => sigma 1 (q ^ (2 * m.factorization q))) hp)

lemma seventeen_dvd_imp_of_solution {m : ℕ} (hm : Odd m) (h17m : 17 ∣ m)
    (heq : sigma 1 (m ^ 2) = m ^ 2 + Nat.totient (m ^ 2)) :
    ∃ p ∈ m.primeFactors, p % 17 = 1 ∧ m.factorization p % 17 = 8 := by
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact absurd hm (by decide)
  have h17sig : 17 ∣ sigma 1 (m ^ 2) := by
    rw [heq, totient_sq, pow_two]
    exact dvd_add (dvd_mul_of_dvd_left h17m m) (dvd_mul_of_dvd_left h17m (Nat.totient m))
  exact (seventeen_dvd_sigma_sq_iff m hm0).mp h17sig

lemma geom_mul_sub_one_nineteen {p : ℕ} (hp : 1 ≤ p) (n : ℕ) :
    (p - 1) * (∑ i ∈ Finset.range n, p ^ i) + 1 = p ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, pow_succ']
    have h1 : (p - 1) * p ^ n + p ^ n = p * p ^ n := by
      calc (p - 1) * p ^ n + p ^ n = (p - 1 + 1) * p ^ n := by ring
        _ = p * p ^ n := by rw [Nat.sub_add_cancel hp]
    omega

lemma dvd_sub_one_iff_mod_eq_one_nineteen {m : ℕ} (hm : 0 < m) :
    (19 ∣ m - 1) ↔ m % 19 = 1 := by
  constructor
  · intro hd
    have h0 : (m - 1) % 19 = 0 := Nat.dvd_iff_mod_eq_zero.mp hd
    have hlt : m % 19 < 19 := Nat.mod_lt m (by norm_num)
    omega
  · intro hm1
    apply Nat.dvd_iff_mod_eq_zero.mpr
    have hlt : m % 19 < 19 := Nat.mod_lt m (by norm_num)
    omega

lemma pow_mod_period_nineteen {p d n q r : ℕ} (hd : p ^ d % 19 = 1)
    (hn : n = d * q + r) : p ^ n % 19 = p ^ r % 19 := by
  rw [hn, pow_add, show p ^ (d * q) = (p ^ d) ^ q by rw [← pow_mul]]
  rw [Nat.mul_mod, Nat.pow_mod, hd]
  simp

lemma geom_zero_mod_nineteen {p : ℕ} (hp : p % 19 = 0) (n : ℕ) :
    (∑ i ∈ Finset.range n, p ^ i) % 19 = if n = 0 then 0 else 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih, if_neg (Nat.succ_ne_zero n)]
    by_cases hn : n = 0
    · subst n
      simp
    · have hpow : p ^ n % 19 = 0 := by
        rw [Nat.pow_mod, hp]
        have hnpos : 0 < n := Nat.pos_of_ne_zero hn
        simp [hnpos.ne']
      rw [if_neg hn, hpow, Nat.add_zero]

lemma geom_one_mod_nineteen {p : ℕ} (hp : p % 19 = 1) (n : ℕ) :
    (∑ i ∈ Finset.range n, p ^ i) % 19 = n % 19 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih, Nat.pow_mod, hp]
    simp only [one_pow]
    omega

lemma nineteen_dvd_sum_iff_pow_mod {p e : ℕ} (hp1 : 1 ≤ p) (hne : p % 19 ≠ 1) :
    (19 ∣ (∑ i ∈ Finset.range (2 * e + 1), p ^ i)) ↔ p ^ (2 * e + 1) % 19 = 1 := by
  have hgeom := geom_mul_sub_one_nineteen hp1 (2 * e + 1)
  have hpos : 1 ≤ p ^ (2 * e + 1) := Nat.one_le_pow _ _ (by omega)
  have hsub : p ^ (2 * e + 1) - 1 = (p - 1) * (∑ i ∈ Finset.range (2 * e + 1), p ^ i) := by
    omega
  have hnot : ¬ 19 ∣ p - 1 := by
    intro hd
    have h0 : (p - 1) % 19 = 0 := Nat.dvd_iff_mod_eq_zero.mp hd
    have hlt : p % 19 < 19 := Nat.mod_lt p (by norm_num : 0 < 19)
    omega
  constructor
  · intro h
    have hd : 19 ∣ p ^ (2 * e + 1) - 1 := by
      rw [hsub]
      exact dvd_mul_of_dvd_right h (p - 1)
    exact (dvd_sub_one_iff_mod_eq_one_nineteen (by omega : 0 < p ^ (2 * e + 1))).mp hd
  · intro hm
    have hd : 19 ∣ p ^ (2 * e + 1) - 1 :=
      (dvd_sub_one_iff_mod_eq_one_nineteen (by omega : 0 < p ^ (2 * e + 1))).mpr hm
    rw [hsub] at hd
    have hprime : Nat.Prime 19 := by norm_num
    rcases (Nat.prime_iff.mp hprime).dvd_mul.mp hd with h | h
    · exact absurd h hnot
    · exact h

lemma small_order_three_mod_nineteen (a r : ℕ) (ha : a = 7 ∨ a = 11) (hr : r < 3) :
    a ^ (2 * r + 1) % 19 = 1 ↔ r = 1 := by
  rcases ha with rfl | rfl <;> interval_cases r <;> norm_num

lemma small_order_nine_mod_nineteen (a r : ℕ)
    (ha : a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 9 ∨ a = 16 ∨ a = 17) (hr : r < 9) :
    a ^ (2 * r + 1) % 19 = 1 ↔ r = 4 := by
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> interval_cases r <;> norm_num

lemma small_even_order_mod_nineteen (a r : ℕ)
    (ha : a = 2 ∨ a = 3 ∨ a = 8 ∨ a = 10 ∨ a = 12 ∨ a = 13 ∨ a = 14 ∨ a = 15 ∨ a = 18)
    (hr : r < 9) : a ^ (2 * r + 1) % 19 ≠ 1 := by
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> interval_cases r <;> norm_num

lemma geom_order_three_mod_nineteen {p e : ℕ} (hp : p % 19 = 7 ∨ p % 19 = 11) :
    (∑ i ∈ Finset.range (2 * e + 1), p ^ i) % 19 = 0 ↔ e % 3 = 1 := by
  have hp1 : 1 ≤ p := by rcases hp with h | h <;> omega
  have hne : p % 19 ≠ 1 := by rcases hp with h | h <;> omega
  rw [← Nat.dvd_iff_mod_eq_zero, nineteen_dvd_sum_iff_pow_mod hp1 hne]
  have h3 : p ^ 3 % 19 = 1 := by
    rcases hp with h | h <;> rw [Nat.pow_mod, h] <;> norm_num
  have hdecomp : 2 * e + 1 = 3 * (2 * (e / 3)) + (2 * (e % 3) + 1) := by
    have := Nat.div_add_mod e 3
    omega
  rw [pow_mod_period_nineteen h3 hdecomp]
  have hb : p ^ (2 * (e % 3) + 1) % 19 = (p % 19) ^ (2 * (e % 3) + 1) % 19 := by rw [Nat.pow_mod]
  rw [hb]
  rcases hp with h | h
  · rw [h]; exact small_order_three_mod_nineteen 7 (e % 3) (Or.inl rfl) (Nat.mod_lt e (by norm_num))
  · rw [h]; exact small_order_three_mod_nineteen 11 (e % 3) (Or.inr rfl) (Nat.mod_lt e (by norm_num))

lemma geom_order_nine_mod_nineteen {p e : ℕ}
    (hp : p % 19 = 4 ∨ p % 19 = 5 ∨ p % 19 = 6 ∨ p % 19 = 9 ∨ p % 19 = 16 ∨ p % 19 = 17) :
    (∑ i ∈ Finset.range (2 * e + 1), p ^ i) % 19 = 0 ↔ e % 9 = 4 := by
  have hp1 : 1 ≤ p := by rcases hp with h | h | h | h | h | h <;> omega
  have hne : p % 19 ≠ 1 := by rcases hp with h | h | h | h | h | h <;> omega
  rw [← Nat.dvd_iff_mod_eq_zero, nineteen_dvd_sum_iff_pow_mod hp1 hne]
  have h9 : p ^ 9 % 19 = 1 := by
    rcases hp with h | h | h | h | h | h <;> rw [Nat.pow_mod, h] <;> norm_num
  have hdecomp : 2 * e + 1 = 9 * (2 * (e / 9)) + (2 * (e % 9) + 1) := by
    have := Nat.div_add_mod e 9
    omega
  rw [pow_mod_period_nineteen h9 hdecomp]
  have hb : p ^ (2 * (e % 9) + 1) % 19 = (p % 19) ^ (2 * (e % 9) + 1) % 19 := by rw [Nat.pow_mod]
  rw [hb]
  rcases hp with h | h | h | h | h | h
  · rw [h]; exact small_order_nine_mod_nineteen 4 (e % 9) (Or.inl rfl) (Nat.mod_lt e (by norm_num))
  · rw [h]; exact small_order_nine_mod_nineteen 5 (e % 9) (Or.inr (Or.inl rfl)) (Nat.mod_lt e (by norm_num))
  · rw [h]; exact small_order_nine_mod_nineteen 6 (e % 9) (Or.inr (Or.inr (Or.inl rfl))) (Nat.mod_lt e (by norm_num))
  · rw [h]; exact small_order_nine_mod_nineteen 9 (e % 9) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (Nat.mod_lt e (by norm_num))
  · rw [h]; exact small_order_nine_mod_nineteen 16 (e % 9) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) (Nat.mod_lt e (by norm_num))
  · rw [h]; exact small_order_nine_mod_nineteen 17 (e % 9) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))) (Nat.mod_lt e (by norm_num))

lemma geom_even_order_mod_nineteen {p e : ℕ}
    (hp : p % 19 = 2 ∨ p % 19 = 3 ∨ p % 19 = 8 ∨ p % 19 = 10 ∨ p % 19 = 12 ∨
      p % 19 = 13 ∨ p % 19 = 14 ∨ p % 19 = 15 ∨ p % 19 = 18) :
    (∑ i ∈ Finset.range (2 * e + 1), p ^ i) % 19 ≠ 0 := by
  have hp1 : 1 ≤ p := by rcases hp with h | h | h | h | h | h | h | h | h <;> omega
  have hne : p % 19 ≠ 1 := by rcases hp with h | h | h | h | h | h | h | h | h <;> omega
  intro hsum0
  have hdvd : 19 ∣ (∑ i ∈ Finset.range (2 * e + 1), p ^ i) :=
    Nat.dvd_iff_mod_eq_zero.mpr hsum0
  have hpow := (nineteen_dvd_sum_iff_pow_mod hp1 hne).mp hdvd
  have h18 : p ^ 18 % 19 = 1 := by
    rcases hp with h | h | h | h | h | h | h | h | h <;> rw [Nat.pow_mod, h] <;> norm_num
  have hdecomp : 2 * e + 1 = 18 * (e / 9) + (2 * (e % 9) + 1) := by
    have := Nat.div_add_mod e 9
    omega
  rw [pow_mod_period_nineteen h18 hdecomp] at hpow
  have hb : p ^ (2 * (e % 9) + 1) % 19 = (p % 19) ^ (2 * (e % 9) + 1) % 19 := by rw [Nat.pow_mod]
  rw [hb] at hpow
  have hsmall : (p % 19) ^ (2 * (e % 9) + 1) % 19 ≠ 1 := by
    rcases hp with h | h | h | h | h | h | h | h | h
    · rw [h]; exact small_even_order_mod_nineteen 2 (e % 9) (Or.inl rfl) (Nat.mod_lt e (by norm_num))
    · rw [h]; exact small_even_order_mod_nineteen 3 (e % 9) (Or.inr (Or.inl rfl)) (Nat.mod_lt e (by norm_num))
    · rw [h]; exact small_even_order_mod_nineteen 8 (e % 9) (Or.inr (Or.inr (Or.inl rfl))) (Nat.mod_lt e (by norm_num))
    · rw [h]; exact small_even_order_mod_nineteen 10 (e % 9) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (Nat.mod_lt e (by norm_num))
    · rw [h]; exact small_even_order_mod_nineteen 12 (e % 9) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) (Nat.mod_lt e (by norm_num))
    · rw [h]; exact small_even_order_mod_nineteen 13 (e % 9) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) (Nat.mod_lt e (by norm_num))
    · rw [h]; exact small_even_order_mod_nineteen 14 (e % 9) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))) (Nat.mod_lt e (by norm_num))
    · rw [h]; exact small_even_order_mod_nineteen 15 (e % 9) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))) (Nat.mod_lt e (by norm_num))
    · rw [h]; exact small_even_order_mod_nineteen 18 (e % 9) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))) (Nat.mod_lt e (by norm_num))
  exact hsmall hpow




lemma nineteen_dvd_sigma_prime_pow {p e : ℕ} (hp : p.Prime) :
    19 ∣ sigma 1 (p ^ (2 * e)) ↔
      (p % 19 = 1 ∧ e % 19 = 9) ∨
      ((p % 19 = 7 ∨ p % 19 = 11) ∧ e % 3 = 1) ∨
      ((p % 19 = 4 ∨ p % 19 = 5 ∨ p % 19 = 6 ∨ p % 19 = 9 ∨
        p % 19 = 16 ∨ p % 19 = 17) ∧ e % 9 = 4) := by
  rw [sigma_one_apply_prime_pow hp, Nat.dvd_iff_mod_eq_zero]
  have hpmod : p % 19 = 0 ∨ p % 19 = 1 ∨
      p % 19 = 2 ∨ p % 19 = 3 ∨ p % 19 = 4 ∨ p % 19 = 5 ∨ p % 19 = 6 ∨
      p % 19 = 7 ∨ p % 19 = 8 ∨ p % 19 = 9 ∨ p % 19 = 10 ∨ p % 19 = 11 ∨
      p % 19 = 12 ∨ p % 19 = 13 ∨ p % 19 = 14 ∨ p % 19 = 15 ∨ p % 19 = 16 ∨
      p % 19 = 17 ∨ p % 19 = 18 := by
    have := Nat.mod_lt p (by norm_num : 0 < 19)
    omega
  rcases hpmod with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · have hz := geom_zero_mod_nineteen h (2 * e + 1)
    have hne : 2 * e + 1 ≠ 0 := by omega
    rw [hz, if_neg hne]
    simp [h]
  · rw [geom_one_mod_nineteen h (2 * e + 1)]
    have hiff : (2 * e + 1) % 19 = 0 ↔ e % 19 = 9 := by omega
    rw [hiff]
    simp [h]
  · have hz := geom_even_order_mod_nineteen (p := p) (e := e) (Or.inl h)
    simp [hz, h]
  · have hz := geom_even_order_mod_nineteen (p := p) (e := e) (Or.inr (Or.inl h))
    simp [hz, h]
  · have hz := geom_order_nine_mod_nineteen (p := p) (e := e) (Or.inl h)
    rw [hz]
    simp [h]
  · have hz := geom_order_nine_mod_nineteen (p := p) (e := e) (Or.inr (Or.inl h))
    rw [hz]
    simp [h]
  · have hz := geom_order_nine_mod_nineteen (p := p) (e := e) (Or.inr (Or.inr (Or.inl h)))
    rw [hz]
    simp [h]
  · have hz := geom_order_three_mod_nineteen (p := p) (e := e) (Or.inl h)
    rw [hz]
    simp [h]
  · have hz := geom_even_order_mod_nineteen (p := p) (e := e) (Or.inr (Or.inr (Or.inl h)))
    simp [hz, h]
  · have hz := geom_order_nine_mod_nineteen (p := p) (e := e) (Or.inr (Or.inr (Or.inr (Or.inl h))))
    rw [hz]
    simp [h]
  · have hz := geom_even_order_mod_nineteen (p := p) (e := e) (Or.inr (Or.inr (Or.inr (Or.inl h))))
    simp [hz, h]
  · have hz := geom_order_three_mod_nineteen (p := p) (e := e) (Or.inr h)
    rw [hz]
    simp [h]
  · have hz := geom_even_order_mod_nineteen (p := p) (e := e) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    simp [hz, h]
  · have hz := geom_even_order_mod_nineteen (p := p) (e := e) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
    simp [hz, h]
  · have hz := geom_even_order_mod_nineteen (p := p) (e := e) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
    simp [hz, h]
  · have hz := geom_even_order_mod_nineteen (p := p) (e := e) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
    simp [hz, h]
  · have hz := geom_order_nine_mod_nineteen (p := p) (e := e) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    rw [hz]
    simp [h]
  · have hz := geom_order_nine_mod_nineteen (p := p) (e := e) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
    rw [hz]
    simp [h]
  · have hz := geom_even_order_mod_nineteen (p := p) (e := e) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))))
    simp [hz, h]

lemma nineteen_dvd_sigma_sq_iff (m : ℕ) (hm0 : m ≠ 0) :
    (19 ∣ sigma 1 (m ^ 2)) ↔
      ∃ p ∈ m.primeFactors,
        (p % 19 = 1 ∧ m.factorization p % 19 = 9) ∨
        ((p % 19 = 7 ∨ p % 19 = 11) ∧ m.factorization p % 3 = 1) ∨
        ((p % 19 = 4 ∨ p % 19 = 5 ∨ p % 19 = 6 ∨ p % 19 = 9 ∨
          p % 19 = 16 ∨ p % 19 = 17) ∧ m.factorization p % 9 = 4) := by
  classical
  have h2 : (2 : ℕ) ≠ 0 := by norm_num
  have hm2 : m ^ 2 ≠ 0 := pow_ne_zero 2 hm0
  have hex : ∀ p ∈ m.primeFactors, (m ^ 2).factorization p = 2 * m.factorization p := by
    intro p hp
    rw [Nat.factorization_pow]
    simp
  have hfac : sigma 1 (m ^ 2) =
      ∏ p ∈ m.primeFactors, sigma 1 (p ^ (2 * m.factorization p)) := by
    rw [isMultiplicative_sigma.multiplicative_factorization _ hm2,
      Nat.prod_factorization_eq_prod_primeFactors, Nat.primeFactors_pow m h2]
    refine Finset.prod_congr rfl (fun p hp => congr_arg (sigma 1) ?_)
    rw [hex p hp]
  rw [hfac]
  have hprime19 : Nat.Prime 19 := by norm_num
  constructor
  · intro hdvd
    have := (Nat.prime_iff.mp hprime19).dvd_finsetProd_iff
      (S := m.primeFactors)
      (g := fun p => sigma 1 (p ^ (2 * m.factorization p)))
    rw [this] at hdvd
    obtain ⟨p, hp, hdiv⟩ := hdvd
    exact ⟨p, hp, (nineteen_dvd_sigma_prime_pow (Nat.prime_of_mem_primeFactors hp)).mp hdiv⟩
  · rintro ⟨p, hp, hcond⟩
    have hdivp : 19 ∣ sigma 1 (p ^ (2 * m.factorization p)) :=
      (nineteen_dvd_sigma_prime_pow (p := p) (e := m.factorization p)
        (Nat.prime_of_mem_primeFactors hp)).mpr hcond
    exact dvd_trans hdivp
      (Finset.dvd_prod_of_mem (fun q => sigma 1 (q ^ (2 * m.factorization q))) hp)

lemma nineteen_dvd_imp_of_solution {m : ℕ} (hm : Odd m) (h19m : 19 ∣ m)
    (heq : sigma 1 (m ^ 2) = m ^ 2 + Nat.totient (m ^ 2)) :
    ∃ p ∈ m.primeFactors,
      (p % 19 = 1 ∧ m.factorization p % 19 = 9) ∨
      ((p % 19 = 7 ∨ p % 19 = 11) ∧ m.factorization p % 3 = 1) ∨
      ((p % 19 = 4 ∨ p % 19 = 5 ∨ p % 19 = 6 ∨ p % 19 = 9 ∨
        p % 19 = 16 ∨ p % 19 = 17) ∧ m.factorization p % 9 = 4) := by
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact absurd hm (by decide)
  have h19sig : 19 ∣ sigma 1 (m ^ 2) := by
    rw [heq, totient_sq, pow_two]
    exact dvd_add (dvd_mul_of_dvd_left h19m m) (dvd_mul_of_dvd_left h19m (Nat.totient m))
  exact (nineteen_dvd_sigma_sq_iff m hm0).mp h19sig


lemma geom_mul_sub_one_twentythree {p : ℕ} (hp : 1 ≤ p) (n : ℕ) :
    (p - 1) * (∑ i ∈ Finset.range n, p ^ i) + 1 = p ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, pow_succ']
    have h1 : (p - 1) * p ^ n + p ^ n = p * p ^ n := by
      calc (p - 1) * p ^ n + p ^ n = (p - 1 + 1) * p ^ n := by ring
        _ = p * p ^ n := by rw [Nat.sub_add_cancel hp]
    omega

lemma dvd_sub_one_iff_mod_eq_one_twentythree {m : ℕ} (hm : 0 < m) :
    (23 ∣ m - 1) ↔ m % 23 = 1 := by
  constructor
  · intro hd
    have h0 : (m - 1) % 23 = 0 := Nat.dvd_iff_mod_eq_zero.mp hd
    have hlt : m % 23 < 23 := Nat.mod_lt m (by norm_num)
    omega
  · intro hm1
    apply Nat.dvd_iff_mod_eq_zero.mpr
    have hlt : m % 23 < 23 := Nat.mod_lt m (by norm_num)
    omega

lemma pow_mod_period_twentythree {p d n q r : ℕ} (hd : p ^ d % 23 = 1)
    (hn : n = d * q + r) : p ^ n % 23 = p ^ r % 23 := by
  rw [hn, pow_add, show p ^ (d * q) = (p ^ d) ^ q by rw [← pow_mul]]
  rw [Nat.mul_mod, Nat.pow_mod, hd]
  simp

lemma geom_zero_mod_twentythree {p : ℕ} (hp : p % 23 = 0) (n : ℕ) :
    (∑ i ∈ Finset.range n, p ^ i) % 23 = if n = 0 then 0 else 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih, if_neg (Nat.succ_ne_zero n)]
    by_cases hn : n = 0
    · subst n
      simp
    · have hpow : p ^ n % 23 = 0 := by
        rw [Nat.pow_mod, hp]
        have hnpos : 0 < n := Nat.pos_of_ne_zero hn
        simp [hnpos.ne']
      rw [if_neg hn, hpow, Nat.add_zero]

lemma geom_one_mod_twentythree {p : ℕ} (hp : p % 23 = 1) (n : ℕ) :
    (∑ i ∈ Finset.range n, p ^ i) % 23 = n % 23 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih, Nat.pow_mod, hp]
    simp only [one_pow]
    omega

lemma twentythree_dvd_sum_iff_pow_mod {p e : ℕ} (hp1 : 1 ≤ p) (hne : p % 23 ≠ 1) :
    (23 ∣ (∑ i ∈ Finset.range (2 * e + 1), p ^ i)) ↔ p ^ (2 * e + 1) % 23 = 1 := by
  have hgeom := geom_mul_sub_one_twentythree hp1 (2 * e + 1)
  have hpos : 1 ≤ p ^ (2 * e + 1) := Nat.one_le_pow _ _ (by omega)
  have hsub : p ^ (2 * e + 1) - 1 = (p - 1) * (∑ i ∈ Finset.range (2 * e + 1), p ^ i) := by
    omega
  have hnot : ¬ 23 ∣ p - 1 := by
    intro hd
    have h0 : (p - 1) % 23 = 0 := Nat.dvd_iff_mod_eq_zero.mp hd
    have hlt : p % 23 < 23 := Nat.mod_lt p (by norm_num : 0 < 23)
    omega
  constructor
  · intro h
    have hd : 23 ∣ p ^ (2 * e + 1) - 1 := by
      rw [hsub]
      exact dvd_mul_of_dvd_right h (p - 1)
    exact (dvd_sub_one_iff_mod_eq_one_twentythree (by omega : 0 < p ^ (2 * e + 1))).mp hd
  · intro hm
    have hd : 23 ∣ p ^ (2 * e + 1) - 1 :=
      (dvd_sub_one_iff_mod_eq_one_twentythree (by omega : 0 < p ^ (2 * e + 1))).mpr hm
    rw [hsub] at hd
    have hprime : Nat.Prime 23 := by norm_num
    rcases (Nat.prime_iff.mp hprime).dvd_mul.mp hd with h | h
    · exact absurd h hnot
    · exact h

lemma small_order_eleven_mod_twentythree (a r : ℕ)
    (ha : a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 6 ∨ a = 8 ∨ a = 9 ∨ a = 12 ∨ a = 13 ∨ a = 16 ∨ a = 18) (hr : r < 11) :
    a ^ (2 * r + 1) % 23 = 1 ↔ r = 5 := by
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> interval_cases r <;> norm_num

lemma small_even_order_mod_twentythree (a r : ℕ)
    (ha : a = 5 ∨ a = 7 ∨ a = 10 ∨ a = 11 ∨ a = 14 ∨ a = 15 ∨ a = 17 ∨ a = 19 ∨ a = 20 ∨ a = 21 ∨ a = 22) (hr : r < 11) :
    a ^ (2 * r + 1) % 23 ≠ 1 := by
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> interval_cases r <;> norm_num

lemma geom_order_eleven_mod_twentythree {p e : ℕ} (hp : p % 23 = 2 ∨ p % 23 = 3 ∨ p % 23 = 4 ∨ p % 23 = 6 ∨ p % 23 = 8 ∨ p % 23 = 9 ∨ p % 23 = 12 ∨ p % 23 = 13 ∨ p % 23 = 16 ∨ p % 23 = 18) :
    (∑ i ∈ Finset.range (2 * e + 1), p ^ i) % 23 = 0 ↔ e % 11 = 5 := by
  have hp1 : 1 ≤ p := by
    by_contra h
    have hp0 : p = 0 := by omega
    subst hp0
    simp at hp
  have hne : p % 23 ≠ 1 := by
    intro h1
    rcases hp with h | h | h | h | h | h | h | h | h | h <;> omega
  rw [← Nat.dvd_iff_mod_eq_zero, twentythree_dvd_sum_iff_pow_mod hp1 hne]
  have h11 : p ^ 11 % 23 = 1 := by
    rcases hp with h | h | h | h | h | h | h | h | h | h <;> rw [Nat.pow_mod, h] <;> norm_num
  have hdecomp : 2 * e + 1 = 11 * (2 * (e / 11)) + (2 * (e % 11) + 1) := by
    have := Nat.div_add_mod e 11
    omega
  rw [pow_mod_period_twentythree h11 hdecomp]
  have hb : p ^ (2 * (e % 11) + 1) % 23 = (p % 23) ^ (2 * (e % 11) + 1) % 23 := by rw [Nat.pow_mod]
  rw [hb]
  exact small_order_eleven_mod_twentythree (p % 23) (e % 11) hp (Nat.mod_lt e (by norm_num))

lemma geom_even_order_mod_twentythree {p e : ℕ} (hp : p % 23 = 5 ∨ p % 23 = 7 ∨ p % 23 = 10 ∨ p % 23 = 11 ∨ p % 23 = 14 ∨ p % 23 = 15 ∨ p % 23 = 17 ∨ p % 23 = 19 ∨ p % 23 = 20 ∨ p % 23 = 21 ∨ p % 23 = 22) :
    (∑ i ∈ Finset.range (2 * e + 1), p ^ i) % 23 ≠ 0 := by
  have hp1 : 1 ≤ p := by
    by_contra h
    have hp0 : p = 0 := by omega
    subst hp0
    simp at hp
  have hne : p % 23 ≠ 1 := by
    intro h1
    rcases hp with h | h | h | h | h | h | h | h | h | h | h <;> omega
  intro hsum0
  have hdvd : 23 ∣ (∑ i ∈ Finset.range (2 * e + 1), p ^ i) :=
    Nat.dvd_iff_mod_eq_zero.mpr hsum0
  have hpow := (twentythree_dvd_sum_iff_pow_mod hp1 hne).mp hdvd
  have h22 : p ^ 22 % 23 = 1 := by
    rcases hp with h | h | h | h | h | h | h | h | h | h | h <;> rw [Nat.pow_mod, h] <;> norm_num
  have hdecomp : 2 * e + 1 = 22 * (e / 11) + (2 * (e % 11) + 1) := by
    have := Nat.div_add_mod e 11
    omega
  rw [pow_mod_period_twentythree h22 hdecomp] at hpow
  have hb : p ^ (2 * (e % 11) + 1) % 23 = (p % 23) ^ (2 * (e % 11) + 1) % 23 := by rw [Nat.pow_mod]
  rw [hb] at hpow
  exact small_even_order_mod_twentythree (p % 23) (e % 11) hp (Nat.mod_lt e (by norm_num)) hpow

lemma twentythree_dvd_sigma_prime_pow {p e : ℕ} (hp : p.Prime) :
    23 ∣ sigma 1 (p ^ (2 * e)) ↔
      (p % 23 = 1 ∧ e % 23 = 11) ∨
      ((p % 23 = 2 ∨ p % 23 = 3 ∨ p % 23 = 4 ∨ p % 23 = 6 ∨ p % 23 = 8 ∨ p % 23 = 9 ∨ p % 23 = 12 ∨ p % 23 = 13 ∨ p % 23 = 16 ∨ p % 23 = 18) ∧ e % 11 = 5) := by
  rw [sigma_one_apply_prime_pow hp, Nat.dvd_iff_mod_eq_zero]
  have hpmod : p % 23 = 0 ∨ p % 23 = 1 ∨ p % 23 = 2 ∨ p % 23 = 3 ∨ p % 23 = 4 ∨ p % 23 = 5 ∨ p % 23 = 6 ∨ p % 23 = 7 ∨ p % 23 = 8 ∨ p % 23 = 9 ∨ p % 23 = 10 ∨ p % 23 = 11 ∨ p % 23 = 12 ∨ p % 23 = 13 ∨ p % 23 = 14 ∨ p % 23 = 15 ∨ p % 23 = 16 ∨ p % 23 = 17 ∨ p % 23 = 18 ∨ p % 23 = 19 ∨ p % 23 = 20 ∨ p % 23 = 21 ∨ p % 23 = 22 := by
    have := Nat.mod_lt p (by norm_num : 0 < 23)
    omega

  rcases hpmod with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h

  · have hz := geom_zero_mod_twentythree h (2 * e + 1)
    have hne : 2 * e + 1 ≠ 0 := by omega
    rw [hz, if_neg hne]
    simp [h]
  · rw [geom_one_mod_twentythree h (2 * e + 1)]
    have hiff : (2 * e + 1) % 23 = 0 ↔ e % 23 = 11 := by omega
    rw [hiff]
    simp [h]
  · have hz := geom_order_eleven_mod_twentythree (p := p) (e := e) (Or.inl h)
    rw [hz]
    simp [h]
  · have hz := geom_order_eleven_mod_twentythree (p := p) (e := e) (Or.inr (Or.inl h))
    rw [hz]
    simp [h]
  · have hz := geom_order_eleven_mod_twentythree (p := p) (e := e) (Or.inr (Or.inr (Or.inl h)))
    rw [hz]
    simp [h]
  · have hz := geom_even_order_mod_twentythree (p := p) (e := e) (Or.inl h)
    simp [hz, h]
  · have hz := geom_order_eleven_mod_twentythree (p := p) (e := e) (Or.inr (Or.inr (Or.inr (Or.inl h))))
    rw [hz]
    simp [h]
  · have hz := geom_even_order_mod_twentythree (p := p) (e := e) (Or.inr (Or.inl h))
    simp [hz, h]
  · have hz := geom_order_eleven_mod_twentythree (p := p) (e := e) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    rw [hz]
    simp [h]
  · have hz := geom_order_eleven_mod_twentythree (p := p) (e := e) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
    rw [hz]
    simp [h]
  · have hz := geom_even_order_mod_twentythree (p := p) (e := e) (Or.inr (Or.inr (Or.inl h)))
    simp [hz, h]
  · have hz := geom_even_order_mod_twentythree (p := p) (e := e) (Or.inr (Or.inr (Or.inr (Or.inl h))))
    simp [hz, h]
  · have hz := geom_order_eleven_mod_twentythree (p := p) (e := e) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
    rw [hz]
    simp [h]
  · have hz := geom_order_eleven_mod_twentythree (p := p) (e := e) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
    rw [hz]
    simp [h]
  · have hz := geom_even_order_mod_twentythree (p := p) (e := e) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    simp [hz, h]
  · have hz := geom_even_order_mod_twentythree (p := p) (e := e) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
    simp [hz, h]
  · have hz := geom_order_eleven_mod_twentythree (p := p) (e := e) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))
    rw [hz]
    simp [h]
  · have hz := geom_even_order_mod_twentythree (p := p) (e := e) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
    simp [hz, h]
  · have hz := geom_order_eleven_mod_twentythree (p := p) (e := e) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))))
    rw [hz]
    simp [h]
  · have hz := geom_even_order_mod_twentythree (p := p) (e := e) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
    simp [hz, h]
  · have hz := geom_even_order_mod_twentythree (p := p) (e := e) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))
    simp [hz, h]
  · have hz := geom_even_order_mod_twentythree (p := p) (e := e) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))
    simp [hz, h]
  · have hz := geom_even_order_mod_twentythree (p := p) (e := e) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))))))
    simp [hz, h]

lemma twentythree_dvd_sigma_sq_iff (m : ℕ) (hm0 : m ≠ 0) :
    (23 ∣ sigma 1 (m ^ 2)) ↔
      ∃ p ∈ m.primeFactors,
        (p % 23 = 1 ∧ m.factorization p % 23 = 11) ∨
        ((p % 23 = 2 ∨ p % 23 = 3 ∨ p % 23 = 4 ∨ p % 23 = 6 ∨ p % 23 = 8 ∨ p % 23 = 9 ∨ p % 23 = 12 ∨ p % 23 = 13 ∨ p % 23 = 16 ∨ p % 23 = 18) ∧ m.factorization p % 11 = 5) := by
  classical
  have h2 : (2 : ℕ) ≠ 0 := by norm_num
  have hm2 : m ^ 2 ≠ 0 := pow_ne_zero 2 hm0
  have hex : ∀ p ∈ m.primeFactors, (m ^ 2).factorization p = 2 * m.factorization p := by
    intro p hp
    rw [Nat.factorization_pow]
    simp
  have hfac : sigma 1 (m ^ 2) =
      ∏ p ∈ m.primeFactors, sigma 1 (p ^ (2 * m.factorization p)) := by
    rw [isMultiplicative_sigma.multiplicative_factorization _ hm2,
      Nat.prod_factorization_eq_prod_primeFactors, Nat.primeFactors_pow m h2]
    refine Finset.prod_congr rfl (fun p hp => congr_arg (sigma 1) ?_)
    rw [hex p hp]
  rw [hfac]
  have hprime23 : Nat.Prime 23 := by norm_num
  constructor
  · intro hdvd
    have := (Nat.prime_iff.mp hprime23).dvd_finsetProd_iff
      (S := m.primeFactors)
      (g := fun p => sigma 1 (p ^ (2 * m.factorization p)))
    rw [this] at hdvd
    obtain ⟨p, hp, hdiv⟩ := hdvd
    exact ⟨p, hp, (twentythree_dvd_sigma_prime_pow (Nat.prime_of_mem_primeFactors hp)).mp hdiv⟩
  · rintro ⟨p, hp, hcond⟩
    have hdivp : 23 ∣ sigma 1 (p ^ (2 * m.factorization p)) :=
      (twentythree_dvd_sigma_prime_pow (p := p) (e := m.factorization p)
        (Nat.prime_of_mem_primeFactors hp)).mpr hcond
    exact dvd_trans hdivp
      (Finset.dvd_prod_of_mem (fun q => sigma 1 (q ^ (2 * m.factorization q))) hp)

lemma twentythree_dvd_imp_of_solution {m : ℕ} (hm : Odd m) (h23m : 23 ∣ m)
    (heq : sigma 1 (m ^ 2) = m ^ 2 + Nat.totient (m ^ 2)) :
    ∃ p ∈ m.primeFactors,
      (p % 23 = 1 ∧ m.factorization p % 23 = 11) ∨
      ((p % 23 = 2 ∨ p % 23 = 3 ∨ p % 23 = 4 ∨ p % 23 = 6 ∨ p % 23 = 8 ∨ p % 23 = 9 ∨ p % 23 = 12 ∨ p % 23 = 13 ∨ p % 23 = 16 ∨ p % 23 = 18) ∧ m.factorization p % 11 = 5) := by
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact absurd hm (by decide)
  have h23sig : 23 ∣ sigma 1 (m ^ 2) := by
    rw [heq, totient_sq, pow_two]
    exact dvd_add (dvd_mul_of_dvd_left h23m m) (dvd_mul_of_dvd_left h23m (Nat.totient m))
  exact (twentythree_dvd_sigma_sq_iff m hm0).mp h23sig


lemma geom_mul_sub_one_twentynine {p : ℕ} (hp : 1 ≤ p) (n : ℕ) :
    (p - 1) * (∑ i ∈ Finset.range n, p ^ i) + 1 = p ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, pow_succ']
    have h1 : (p - 1) * p ^ n + p ^ n = p * p ^ n := by
      calc (p - 1) * p ^ n + p ^ n = (p - 1 + 1) * p ^ n := by ring
        _ = p * p ^ n := by rw [Nat.sub_add_cancel hp]
    omega

lemma dvd_sub_one_iff_mod_eq_one_twentynine {m : ℕ} (hm : 0 < m) :
    (29 ∣ m - 1) ↔ m % 29 = 1 := by
  constructor
  · intro hd
    have h0 : (m - 1) % 29 = 0 := Nat.dvd_iff_mod_eq_zero.mp hd
    have hlt : m % 29 < 29 := Nat.mod_lt m (by norm_num)
    omega
  · intro hm1
    apply Nat.dvd_iff_mod_eq_zero.mpr
    have hlt : m % 29 < 29 := Nat.mod_lt m (by norm_num)
    omega

lemma pow_mod_period_twentynine {p d n q r : ℕ} (hd : p ^ d % 29 = 1)
    (hn : n = d * q + r) : p ^ n % 29 = p ^ r % 29 := by
  rw [hn, pow_add, show p ^ (d * q) = (p ^ d) ^ q by rw [← pow_mul]]
  rw [Nat.mul_mod, Nat.pow_mod, hd]
  simp

lemma geom_zero_mod_twentynine {p : ℕ} (hp : p % 29 = 0) (n : ℕ) :
    (∑ i ∈ Finset.range n, p ^ i) % 29 = if n = 0 then 0 else 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih, if_neg (Nat.succ_ne_zero n)]
    by_cases hn : n = 0
    · subst n
      simp
    · have hpow : p ^ n % 29 = 0 := by
        rw [Nat.pow_mod, hp]
        have hnpos : 0 < n := Nat.pos_of_ne_zero hn
        simp [hnpos.ne']
      rw [if_neg hn, hpow, Nat.add_zero]

lemma geom_one_mod_twentynine {p : ℕ} (hp : p % 29 = 1) (n : ℕ) :
    (∑ i ∈ Finset.range n, p ^ i) % 29 = n % 29 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih, Nat.pow_mod, hp]
    simp only [one_pow]
    omega

lemma twentynine_dvd_sum_iff_pow_mod {p e : ℕ} (hp1 : 1 ≤ p) (hne : p % 29 ≠ 1) :
    (29 ∣ (∑ i ∈ Finset.range (2 * e + 1), p ^ i)) ↔ p ^ (2 * e + 1) % 29 = 1 := by
  have hgeom := geom_mul_sub_one_twentynine hp1 (2 * e + 1)
  have hpos : 1 ≤ p ^ (2 * e + 1) := Nat.one_le_pow _ _ (by omega)
  have hsub : p ^ (2 * e + 1) - 1 = (p - 1) * (∑ i ∈ Finset.range (2 * e + 1), p ^ i) := by
    omega
  have hnot : ¬ 29 ∣ p - 1 := by
    intro hd
    have h0 : (p - 1) % 29 = 0 := Nat.dvd_iff_mod_eq_zero.mp hd
    have hlt : p % 29 < 29 := Nat.mod_lt p (by norm_num : 0 < 29)
    omega
  constructor
  · intro h
    have hd : 29 ∣ p ^ (2 * e + 1) - 1 := by
      rw [hsub]
      exact dvd_mul_of_dvd_right h (p - 1)
    exact (dvd_sub_one_iff_mod_eq_one_twentynine (by omega : 0 < p ^ (2 * e + 1))).mp hd
  · intro hm
    have hd : 29 ∣ p ^ (2 * e + 1) - 1 :=
      (dvd_sub_one_iff_mod_eq_one_twentynine (by omega : 0 < p ^ (2 * e + 1))).mpr hm
    rw [hsub] at hd
    have hprime : Nat.Prime 29 := by norm_num
    rcases (Nat.prime_iff.mp hprime).dvd_mul.mp hd with h | h
    · exact absurd h hnot
    · exact h

lemma small_order_seven_mod_twentynine (a r : ℕ)
    (ha : a = 7 ∨ a = 16 ∨ a = 20 ∨ a = 23 ∨ a = 24 ∨ a = 25) (hr : r < 7) :
    a ^ (2 * r + 1) % 29 = 1 ↔ r = 3 := by
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> interval_cases r <;> norm_num

lemma small_even_order_mod_twentynine (a r : ℕ)
    (ha : a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 8 ∨ a = 9 ∨ a = 10 ∨ a = 11 ∨ a = 12 ∨ a = 13 ∨ a = 14 ∨ a = 15 ∨ a = 17 ∨ a = 18 ∨ a = 19 ∨ a = 21 ∨ a = 22 ∨ a = 26 ∨ a = 27 ∨ a = 28) (hr : r < 14) :
    a ^ (2 * r + 1) % 29 ≠ 1 := by
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> interval_cases r <;> norm_num

lemma geom_order_seven_mod_twentynine {p e : ℕ} (hp : p % 29 = 7 ∨ p % 29 = 16 ∨ p % 29 = 20 ∨ p % 29 = 23 ∨ p % 29 = 24 ∨ p % 29 = 25) :
    (∑ i ∈ Finset.range (2 * e + 1), p ^ i) % 29 = 0 ↔ e % 7 = 3 := by
  have hp1 : 1 ≤ p := by
    by_contra h
    have hp0 : p = 0 := by omega
    subst hp0
    simp at hp
  have hne : p % 29 ≠ 1 := by
    intro h1
    rcases hp with h | h | h | h | h | h <;> omega
  rw [← Nat.dvd_iff_mod_eq_zero, twentynine_dvd_sum_iff_pow_mod hp1 hne]
  have h7 : p ^ 7 % 29 = 1 := by
    rcases hp with h | h | h | h | h | h <;> rw [Nat.pow_mod, h] <;> norm_num
  have hdecomp : 2 * e + 1 = 7 * (2 * (e / 7)) + (2 * (e % 7) + 1) := by
    have := Nat.div_add_mod e 7
    omega
  rw [pow_mod_period_twentynine h7 hdecomp]
  have hb : p ^ (2 * (e % 7) + 1) % 29 = (p % 29) ^ (2 * (e % 7) + 1) % 29 := by rw [Nat.pow_mod]
  rw [hb]
  exact small_order_seven_mod_twentynine (p % 29) (e % 7) hp (Nat.mod_lt e (by norm_num))

lemma geom_even_order_mod_twentynine {p e : ℕ} (hp : p % 29 = 2 ∨ p % 29 = 3 ∨ p % 29 = 4 ∨ p % 29 = 5 ∨ p % 29 = 6 ∨ p % 29 = 8 ∨ p % 29 = 9 ∨ p % 29 = 10 ∨ p % 29 = 11 ∨ p % 29 = 12 ∨ p % 29 = 13 ∨ p % 29 = 14 ∨ p % 29 = 15 ∨ p % 29 = 17 ∨ p % 29 = 18 ∨ p % 29 = 19 ∨ p % 29 = 21 ∨ p % 29 = 22 ∨ p % 29 = 26 ∨ p % 29 = 27 ∨ p % 29 = 28) :
    (∑ i ∈ Finset.range (2 * e + 1), p ^ i) % 29 ≠ 0 := by
  have hp1 : 1 ≤ p := by
    by_contra h
    have hp0 : p = 0 := by omega
    subst hp0
    simp at hp
  have hne : p % 29 ≠ 1 := by
    intro h1
    rcases hp with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  intro hsum0
  have hdvd : 29 ∣ (∑ i ∈ Finset.range (2 * e + 1), p ^ i) :=
    Nat.dvd_iff_mod_eq_zero.mpr hsum0
  have hpow := (twentynine_dvd_sum_iff_pow_mod hp1 hne).mp hdvd
  have h28 : p ^ 28 % 29 = 1 := by
    rcases hp with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> rw [Nat.pow_mod, h] <;> norm_num
  have hdecomp : 2 * e + 1 = 28 * (e / 14) + (2 * (e % 14) + 1) := by
    have := Nat.div_add_mod e 14
    omega
  rw [pow_mod_period_twentynine h28 hdecomp] at hpow
  have hb : p ^ (2 * (e % 14) + 1) % 29 = (p % 29) ^ (2 * (e % 14) + 1) % 29 := by rw [Nat.pow_mod]
  rw [hb] at hpow
  exact small_even_order_mod_twentynine (p % 29) (e % 14) hp (Nat.mod_lt e (by norm_num)) hpow

lemma twentynine_dvd_sigma_prime_pow {p e : ℕ} (hp : p.Prime) :
    29 ∣ sigma 1 (p ^ (2 * e)) ↔
      (p % 29 = 1 ∧ e % 29 = 14) ∨
      ((p % 29 = 7 ∨ p % 29 = 16 ∨ p % 29 = 20 ∨ p % 29 = 23 ∨ p % 29 = 24 ∨ p % 29 = 25) ∧ e % 7 = 3) := by
  rw [sigma_one_apply_prime_pow hp, Nat.dvd_iff_mod_eq_zero]
  have hpmod : p % 29 = 0 ∨ p % 29 = 1 ∨ p % 29 = 2 ∨ p % 29 = 3 ∨ p % 29 = 4 ∨ p % 29 = 5 ∨ p % 29 = 6 ∨ p % 29 = 7 ∨ p % 29 = 8 ∨ p % 29 = 9 ∨ p % 29 = 10 ∨ p % 29 = 11 ∨ p % 29 = 12 ∨ p % 29 = 13 ∨ p % 29 = 14 ∨ p % 29 = 15 ∨ p % 29 = 16 ∨ p % 29 = 17 ∨ p % 29 = 18 ∨ p % 29 = 19 ∨ p % 29 = 20 ∨ p % 29 = 21 ∨ p % 29 = 22 ∨ p % 29 = 23 ∨ p % 29 = 24 ∨ p % 29 = 25 ∨ p % 29 = 26 ∨ p % 29 = 27 ∨ p % 29 = 28 := by
    have := Nat.mod_lt p (by norm_num : 0 < 29)
    omega

  rcases hpmod with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h

  · have hz := geom_zero_mod_twentynine h (2 * e + 1)
    have hne : 2 * e + 1 ≠ 0 := by omega
    rw [hz, if_neg hne]
    simp [h]
  · rw [geom_one_mod_twentynine h (2 * e + 1)]
    have hiff : (2 * e + 1) % 29 = 0 ↔ e % 29 = 14 := by omega
    rw [hiff]
    simp [h]
  · have hz := geom_even_order_mod_twentynine (p := p) (e := e) (Or.inl h)
    simp [hz, h]
  · have hz := geom_even_order_mod_twentynine (p := p) (e := e) (Or.inr (Or.inl h))
    simp [hz, h]
  · have hz := geom_even_order_mod_twentynine (p := p) (e := e) (Or.inr (Or.inr (Or.inl h)))
    simp [hz, h]
  · have hz := geom_even_order_mod_twentynine (p := p) (e := e) (Or.inr (Or.inr (Or.inr (Or.inl h))))
    simp [hz, h]
  · have hz := geom_even_order_mod_twentynine (p := p) (e := e) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    simp [hz, h]
  · have hz := geom_order_seven_mod_twentynine (p := p) (e := e) (Or.inl h)
    rw [hz]
    simp [h]
  · have hz := geom_even_order_mod_twentynine (p := p) (e := e) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
    simp [hz, h]
  · have hz := geom_even_order_mod_twentynine (p := p) (e := e) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
    simp [hz, h]
  · have hz := geom_even_order_mod_twentynine (p := p) (e := e) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
    simp [hz, h]
  · have hz := geom_even_order_mod_twentynine (p := p) (e := e) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))
    simp [hz, h]
  · have hz := geom_even_order_mod_twentynine (p := p) (e := e) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))
    simp [hz, h]
  · have hz := geom_even_order_mod_twentynine (p := p) (e := e) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))
    simp [hz, h]
  · have hz := geom_even_order_mod_twentynine (p := p) (e := e) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))
    simp [hz, h]
  · have hz := geom_even_order_mod_twentynine (p := p) (e := e) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))
    simp [hz, h]
  · have hz := geom_order_seven_mod_twentynine (p := p) (e := e) (Or.inr (Or.inl h))
    rw [hz]
    simp [h]
  · have hz := geom_even_order_mod_twentynine (p := p) (e := e) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))
    simp [hz, h]
  · have hz := geom_even_order_mod_twentynine (p := p) (e := e) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))
    simp [hz, h]
  · have hz := geom_even_order_mod_twentynine (p := p) (e := e) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))
    simp [hz, h]
  · have hz := geom_order_seven_mod_twentynine (p := p) (e := e) (Or.inr (Or.inr (Or.inl h)))
    rw [hz]
    simp [h]
  · have hz := geom_even_order_mod_twentynine (p := p) (e := e) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))
    simp [hz, h]
  · have hz := geom_even_order_mod_twentynine (p := p) (e := e) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))
    simp [hz, h]
  · have hz := geom_order_seven_mod_twentynine (p := p) (e := e) (Or.inr (Or.inr (Or.inr (Or.inl h))))
    rw [hz]
    simp [h]
  · have hz := geom_order_seven_mod_twentynine (p := p) (e := e) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    rw [hz]
    simp [h]
  · have hz := geom_order_seven_mod_twentynine (p := p) (e := e) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
    rw [hz]
    simp [h]
  · have hz := geom_even_order_mod_twentynine (p := p) (e := e) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))
    simp [hz, h]
  · have hz := geom_even_order_mod_twentynine (p := p) (e := e) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))
    simp [hz, h]
  · have hz := geom_even_order_mod_twentynine (p := p) (e := e) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))))))))))))))))
    simp [hz, h]

lemma twentynine_dvd_sigma_sq_iff (m : ℕ) (hm0 : m ≠ 0) :
    (29 ∣ sigma 1 (m ^ 2)) ↔
      ∃ p ∈ m.primeFactors,
        (p % 29 = 1 ∧ m.factorization p % 29 = 14) ∨
        ((p % 29 = 7 ∨ p % 29 = 16 ∨ p % 29 = 20 ∨ p % 29 = 23 ∨ p % 29 = 24 ∨ p % 29 = 25) ∧ m.factorization p % 7 = 3) := by
  classical
  have h2 : (2 : ℕ) ≠ 0 := by norm_num
  have hm2 : m ^ 2 ≠ 0 := pow_ne_zero 2 hm0
  have hex : ∀ p ∈ m.primeFactors, (m ^ 2).factorization p = 2 * m.factorization p := by
    intro p hp
    rw [Nat.factorization_pow]
    simp
  have hfac : sigma 1 (m ^ 2) =
      ∏ p ∈ m.primeFactors, sigma 1 (p ^ (2 * m.factorization p)) := by
    rw [isMultiplicative_sigma.multiplicative_factorization _ hm2,
      Nat.prod_factorization_eq_prod_primeFactors, Nat.primeFactors_pow m h2]
    refine Finset.prod_congr rfl (fun p hp => congr_arg (sigma 1) ?_)
    rw [hex p hp]
  rw [hfac]
  have hprime29 : Nat.Prime 29 := by norm_num
  constructor
  · intro hdvd
    have := (Nat.prime_iff.mp hprime29).dvd_finsetProd_iff
      (S := m.primeFactors)
      (g := fun p => sigma 1 (p ^ (2 * m.factorization p)))
    rw [this] at hdvd
    obtain ⟨p, hp, hdiv⟩ := hdvd
    exact ⟨p, hp, (twentynine_dvd_sigma_prime_pow (Nat.prime_of_mem_primeFactors hp)).mp hdiv⟩
  · rintro ⟨p, hp, hcond⟩
    have hdivp : 29 ∣ sigma 1 (p ^ (2 * m.factorization p)) :=
      (twentynine_dvd_sigma_prime_pow (p := p) (e := m.factorization p)
        (Nat.prime_of_mem_primeFactors hp)).mpr hcond
    exact dvd_trans hdivp
      (Finset.dvd_prod_of_mem (fun q => sigma 1 (q ^ (2 * m.factorization q))) hp)

lemma twentynine_dvd_imp_of_solution {m : ℕ} (hm : Odd m) (h29m : 29 ∣ m)
    (heq : sigma 1 (m ^ 2) = m ^ 2 + Nat.totient (m ^ 2)) :
    ∃ p ∈ m.primeFactors,
      (p % 29 = 1 ∧ m.factorization p % 29 = 14) ∨
      ((p % 29 = 7 ∨ p % 29 = 16 ∨ p % 29 = 20 ∨ p % 29 = 23 ∨ p % 29 = 24 ∨ p % 29 = 25) ∧ m.factorization p % 7 = 3) := by
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact absurd hm (by decide)
  have h29sig : 29 ∣ sigma 1 (m ^ 2) := by
    rw [heq, totient_sq, pow_two]
    exact dvd_add (dvd_mul_of_dvd_left h29m m) (dvd_mul_of_dvd_left h29m (Nat.totient m))
  exact (twentynine_dvd_sigma_sq_iff m hm0).mp h29sig


lemma geom_mul_sub_one_three {p : ℕ} (hp : 1 ≤ p) (n : ℕ) :
    (p - 1) * (∑ i ∈ Finset.range n, p ^ i) + 1 = p ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, pow_succ']
    have h1 : (p - 1) * p ^ n + p ^ n = p * p ^ n := by
      calc (p - 1) * p ^ n + p ^ n = (p - 1 + 1) * p ^ n := by ring
        _ = p * p ^ n := by rw [Nat.sub_add_cancel hp]
    omega

lemma dvd_sub_one_iff_mod_eq_one_three {m : ℕ} (hm : 0 < m) :
    (3 ∣ m - 1) ↔ m % 3 = 1 := by
  constructor
  · intro hd
    have h0 : (m - 1) % 3 = 0 := Nat.dvd_iff_mod_eq_zero.mp hd
    have hlt : m % 3 < 3 := Nat.mod_lt m (by norm_num)
    omega
  · intro hm1
    apply Nat.dvd_iff_mod_eq_zero.mpr
    have hlt : m % 3 < 3 := Nat.mod_lt m (by norm_num)
    omega

lemma three_dvd_sum_iff_pow_mod {p e : ℕ} (hp1 : 1 ≤ p) (hne : p % 3 ≠ 1) :
    (3 ∣ (∑ i ∈ Finset.range (2 * e + 1), p ^ i)) ↔ p ^ (2 * e + 1) % 3 = 1 := by
  have hgeom := geom_mul_sub_one_three hp1 (2 * e + 1)
  have hpos : 1 ≤ p ^ (2 * e + 1) := Nat.one_le_pow _ _ (by omega)
  have hsub : p ^ (2 * e + 1) - 1 = (p - 1) * (∑ i ∈ Finset.range (2 * e + 1), p ^ i) := by
    omega
  have hnot : ¬ 3 ∣ p - 1 := by
    intro hd
    have h0 : (p - 1) % 3 = 0 := Nat.dvd_iff_mod_eq_zero.mp hd
    have hlt : p % 3 < 3 := Nat.mod_lt p (by norm_num : 0 < 3)
    omega
  constructor
  · intro h
    have hd : 3 ∣ p ^ (2 * e + 1) - 1 := by
      rw [hsub]
      exact dvd_mul_of_dvd_right h (p - 1)
    exact (dvd_sub_one_iff_mod_eq_one_three (by omega : 0 < p ^ (2 * e + 1))).mp hd
  · intro hm
    have hd : 3 ∣ p ^ (2 * e + 1) - 1 :=
      (dvd_sub_one_iff_mod_eq_one_three (by omega : 0 < p ^ (2 * e + 1))).mpr hm
    rw [hsub] at hd
    have hprime : Nat.Prime 3 := by norm_num
    rcases (Nat.prime_iff.mp hprime).dvd_mul.mp hd with h | h
    · exact absurd h hnot
    · exact h

lemma geom_zero_mod_three {p : ℕ} (hp : p % 3 = 0) (n : ℕ) :
    (∑ i ∈ Finset.range n, p ^ i) % 3 = if n = 0 then 0 else 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih, if_neg (Nat.succ_ne_zero n)]
    by_cases hn : n = 0
    · subst n
      simp
    · have hpow : p ^ n % 3 = 0 := by
        rw [Nat.pow_mod, hp]
        have hnpos : 0 < n := Nat.pos_of_ne_zero hn
        simp [hnpos.ne']
      rw [if_neg hn, hpow, Nat.add_zero]

lemma geom_one_mod_three {p : ℕ} (hp : p % 3 = 1) (n : ℕ) :
    (∑ i ∈ Finset.range n, p ^ i) % 3 = n % 3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih, Nat.pow_mod, hp]
    simp only [one_pow]
    omega

lemma pow_odd_two_mod_three (e : ℕ) : 2 ^ (2 * e + 1) % 3 = 2 := by
  induction e with
  | zero => norm_num
  | succ e ih =>
    rw [show 2 * (e + 1) + 1 = (2 * e + 1) + 2 by ring, pow_add, Nat.mul_mod, ih]
    norm_num

lemma three_dvd_sigma_prime_pow {p e : ℕ} (hp : p.Prime) :
    3 ∣ sigma 1 (p ^ (2 * e)) ↔ p % 3 = 1 ∧ e % 3 = 1 := by
  rw [sigma_one_apply_prime_pow hp, Nat.dvd_iff_mod_eq_zero]
  have hpmod : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by
    have := Nat.mod_lt p (by norm_num : 0 < 3)
    omega
  rcases hpmod with h | h | h
  · have hz := geom_zero_mod_three h (2 * e + 1)
    have hne : 2 * e + 1 ≠ 0 := by omega
    rw [hz, if_neg hne]
    simp [h]
  · rw [geom_one_mod_three h (2 * e + 1)]
    have hiff : (2 * e + 1) % 3 = 0 ↔ e % 3 = 1 := by omega
    rw [hiff]
    simp [h]
  · have hz : (∑ i ∈ Finset.range (2 * e + 1), p ^ i) % 3 ≠ 0 := by
      intro hzero
      have hdvd : 3 ∣ (∑ i ∈ Finset.range (2 * e + 1), p ^ i) :=
        Nat.dvd_iff_mod_eq_zero.mpr hzero
      have hp1 : 1 ≤ p := by
        rcases Nat.eq_zero_or_pos p with hp0 | hp1
        · subst p
          simp at h
        · exact hp1
      have hne : p % 3 ≠ 1 := by omega
      have hpow := (three_dvd_sum_iff_pow_mod hp1 hne).mp hdvd
      have hpowmod : p ^ (2 * e + 1) % 3 = 2 := by
        rw [Nat.pow_mod, h]
        exact pow_odd_two_mod_three e
      omega
    simp [hz, h]

lemma three_dvd_sigma_sq_iff (m : ℕ) (hm0 : m ≠ 0) :
    (3 ∣ sigma 1 (m ^ 2)) ↔
      ∃ p ∈ m.primeFactors, p % 3 = 1 ∧ m.factorization p % 3 = 1 := by
  classical
  have h2 : (2 : ℕ) ≠ 0 := by norm_num
  have hm2 : m ^ 2 ≠ 0 := pow_ne_zero 2 hm0
  have hex : ∀ p ∈ m.primeFactors, (m ^ 2).factorization p = 2 * m.factorization p := by
    intro p hp
    rw [Nat.factorization_pow]
    simp
  have hfac : sigma 1 (m ^ 2) =
      ∏ p ∈ m.primeFactors, sigma 1 (p ^ (2 * m.factorization p)) := by
    rw [isMultiplicative_sigma.multiplicative_factorization _ hm2,
      Nat.prod_factorization_eq_prod_primeFactors, Nat.primeFactors_pow m h2]
    refine Finset.prod_congr rfl (fun p hp => congr_arg (sigma 1) ?_)
    rw [hex p hp]
  rw [hfac]
  have hprime3 : Nat.Prime 3 := by norm_num
  constructor
  · intro hdvd
    have := (Nat.prime_iff.mp hprime3).dvd_finsetProd_iff
      (S := m.primeFactors)
      (g := fun p => sigma 1 (p ^ (2 * m.factorization p)))
    rw [this] at hdvd
    obtain ⟨p, hp, hdiv⟩ := hdvd
    exact ⟨p, hp, (three_dvd_sigma_prime_pow (Nat.prime_of_mem_primeFactors hp)).mp hdiv⟩
  · rintro ⟨p, hp, hcond⟩
    have hdivp : 3 ∣ sigma 1 (p ^ (2 * m.factorization p)) :=
      (three_dvd_sigma_prime_pow (p := p) (e := m.factorization p)
        (Nat.prime_of_mem_primeFactors hp)).mpr hcond
    exact dvd_trans hdivp
      (Finset.dvd_prod_of_mem (fun q => sigma 1 (q ^ (2 * m.factorization q))) hp)

lemma totient_sq_three (m : ℕ) : Nat.totient (m ^ 2) = m * Nat.totient m := by
  rcases Nat.eq_zero_or_pos m with h | h
  · subst h
    simp
  have key := Nat.totient_gcd_mul_totient_mul m m
  rw [Nat.gcd_self] at key
  have hpos : 0 < Nat.totient m := Nat.totient_pos.2 h
  rw [sq]
  have : Nat.totient m * Nat.totient (m * m) = Nat.totient m * (m * Nat.totient m) := by
    rw [key]
    ring
  exact Nat.eq_of_mul_eq_mul_left hpos this

lemma three_dvd_imp_of_solution {m : ℕ} (hm : Odd m) (h3m : 3 ∣ m)
    (heq : sigma 1 (m ^ 2) = m ^ 2 + Nat.totient (m ^ 2)) :
    ∃ p ∈ m.primeFactors, p % 3 = 1 ∧ m.factorization p % 3 = 1 := by
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact absurd hm (by decide)
  have h3sig : 3 ∣ sigma 1 (m ^ 2) := by
    rw [heq, totient_sq_three, pow_two]
    exact dvd_add (dvd_mul_of_dvd_left h3m m) (dvd_mul_of_dvd_left h3m (Nat.totient m))
  exact (three_dvd_sigma_sq_iff m hm0).mp h3sig


lemma sigma_prime_pow_ge_three_terms {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a) :
    ((p : ℚ) ^ (2 * a - 2) + (p : ℚ) ^ (2 * a - 1) + (p : ℚ) ^ (2 * a)) ≤
      (sigma 1 (p ^ (2 * a)) : ℚ) := by
  rw [sigma_one_apply_prime_pow hp]
  have hsum_nat : p ^ (2 * a - 2) + p ^ (2 * a - 1) + p ^ (2 * a) ≤
      ∑ i ∈ Finset.range (2 * a + 1), p ^ i := by
    have hsplit : 2 * a + 1 = (2 * a - 2) + 3 := by omega
    rw [hsplit, Finset.sum_range_add]
    have htail : (∑ i ∈ Finset.range 3, p ^ ((2 * a - 2) + i))
        = p ^ (2 * a - 2) + p ^ (2 * a - 1) + p ^ (2 * a) := by
      have h1 : (2 * a - 2) + 1 = 2 * a - 1 := by omega
      have h2 : (2 * a - 2) + 2 = 2 * a := by omega
      simp [Finset.sum_range_succ, h1, h2, add_assoc]
    rw [htail]
    omega
  exact_mod_cast hsum_nat

lemma sigma_prime_pow_ratio_ge {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a) :
    (p : ℚ) ^ (2 * a) * (1 + (p : ℚ)⁻¹ + ((p : ℚ)⁻¹) ^ 2) ≤
      (sigma 1 (p ^ (2 * a)) : ℚ) := by
  have hp_ne : (p : ℚ) ≠ 0 := by
    exact_mod_cast hp.ne_zero
  have hpow : (p : ℚ) ^ (2 * a) = (p : ℚ) ^ 2 * (p : ℚ) ^ (2 * a - 2) := by
    rw [← pow_add]
    congr 1
    omega
  have hpow1 : (p : ℚ) ^ (2 * a - 1) = (p : ℚ) * (p : ℚ) ^ (2 * a - 2) := by
    calc (p : ℚ) ^ (2 * a - 1) = (p : ℚ) ^ (1 + (2 * a - 2)) := by
          congr 1
          omega
      _ = (p : ℚ) ^ 1 * (p : ℚ) ^ (2 * a - 2) := by rw [pow_add]
      _ = (p : ℚ) * (p : ℚ) ^ (2 * a - 2) := by rw [pow_one]
  have hEq : (p : ℚ) ^ (2 * a) * (1 + (p : ℚ)⁻¹ + ((p : ℚ)⁻¹) ^ 2)
      = (p : ℚ) ^ (2 * a - 2) + (p : ℚ) ^ (2 * a - 1) + (p : ℚ) ^ (2 * a) := by
    calc (p : ℚ) ^ (2 * a) * (1 + (p : ℚ)⁻¹ + ((p : ℚ)⁻¹) ^ 2)
        = ((p : ℚ) ^ 2 * (p : ℚ) ^ (2 * a - 2)) *
            (1 + (p : ℚ)⁻¹ + ((p : ℚ)⁻¹) ^ 2) := by rw [hpow]
      _ = (p : ℚ) ^ (2 * a - 2) *
            ((p : ℚ) ^ 2 * (1 + (p : ℚ)⁻¹ + ((p : ℚ)⁻¹) ^ 2)) := by ring
      _ = (p : ℚ) ^ (2 * a - 2) * ((p : ℚ) ^ 2 + (p : ℚ) + 1) := by
            congr 1
            field_simp [hp_ne]
      _ = (p : ℚ) ^ (2 * a - 2) + (p : ℚ) ^ (2 * a - 1) + (p : ℚ) ^ (2 * a) := by
            rw [hpow1, hpow]
            ring
  rw [hEq]
  simpa [add_comm, add_left_comm, add_assoc] using sigma_prime_pow_ge_three_terms hp ha

lemma prod_geometric_le_sigma_ratio (m : ℕ) (hm0 : m ≠ 0) :
    ∏ p ∈ m.primeFactors, (1 + (p : ℚ)⁻¹ + ((p : ℚ)⁻¹) ^ 2) ≤
      (sigma 1 (m ^ 2) : ℚ) / (m ^ 2 : ℚ) := by
  have h2 : (2 : ℕ) ≠ 0 := by norm_num
  have hm2 : m ^ 2 ≠ 0 := pow_ne_zero 2 hm0
  have hfac : sigma 1 (m ^ 2) =
      ∏ p ∈ m.primeFactors, sigma 1 (p ^ (2 * m.factorization p)) := by
    rw [isMultiplicative_sigma.multiplicative_factorization _ hm2,
      Nat.prod_factorization_eq_prod_primeFactors, Nat.primeFactors_pow m h2]
    refine Finset.prod_congr rfl (fun p hp => congr_arg (sigma 1) ?_)
    rw [Nat.factorization_pow]; simp
  have hmfac : m ^ 2 = ∏ p ∈ m.primeFactors, p ^ (2 * m.factorization p) := by
    calc m ^ 2 = ∏ p ∈ (m ^ 2).primeFactors, p ^ ((m ^ 2).factorization p) :=
          Nat.prod_primeFactors_pow_factorization hm2
      _ = ∏ p ∈ m.primeFactors, p ^ (2 * m.factorization p) := by
          rw [Nat.primeFactors_pow m h2]
          refine Finset.prod_congr rfl (fun p hp => ?_)
          rw [Nat.factorization_pow]; simp
  have hper : ∀ p : ℕ, p ∈ m.primeFactors →
      (p : ℚ) ^ (2 * m.factorization p) * (1 + (p : ℚ)⁻¹ + ((p : ℚ)⁻¹) ^ 2) ≤
        (sigma 1 (p ^ (2 * m.factorization p)) : ℚ) := by
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpos : 0 < m.factorization p :=
      hpp.factorization_pos_of_dvd hm0 (Nat.dvd_of_mem_primeFactors hp)
    exact sigma_prime_pow_ratio_ge hpp (by omega)
  have hprod := Finset.prod_le_prod
    (s := m.primeFactors)
    (f := fun p : ℕ => (p : ℚ) ^ (2 * m.factorization p) *
      (1 + (p : ℚ)⁻¹ + ((p : ℚ)⁻¹) ^ 2))
    (g := fun p : ℕ => (sigma 1 (p ^ (2 * m.factorization p)) : ℚ))
    (fun p hp => by
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hpne : (p : ℚ) ≠ 0 := by exact_mod_cast hpp.ne_zero
      have hpnn : (0 : ℚ) ≤ (p : ℚ) := by positivity
      have hp1 : (0 : ℚ) ≤ (p : ℚ)⁻¹ := inv_nonneg.mpr hpnn
      have hp2 : (0 : ℚ) ≤ ((p : ℚ)⁻¹) ^ 2 := sq_nonneg _
      have hpow : (0 : ℚ) ≤ (p : ℚ) ^ (2 * m.factorization p) := by positivity
      nlinarith [hp1, hp2, hpow]) hper
  have hright : ∏ p ∈ m.primeFactors, (sigma 1 (p ^ (2 * m.factorization p)) : ℚ)
      = (sigma 1 (m ^ 2) : ℚ) := by
    rw [hfac]
    push_cast
    rfl
  have hleft : ∏ p ∈ m.primeFactors,
      ((p : ℚ) ^ (2 * m.factorization p) * (1 + (p : ℚ)⁻¹ + ((p : ℚ)⁻¹) ^ 2))
      = (m ^ 2 : ℚ) * ∏ p ∈ m.primeFactors, (1 + (p : ℚ)⁻¹ + ((p : ℚ)⁻¹) ^ 2) := by
    rw [Finset.prod_mul_distrib]
    have hcast : (∏ p ∈ m.primeFactors, ((p : ℚ) ^ (2 * m.factorization p)))
        = ((∏ p ∈ m.primeFactors, p ^ (2 * m.factorization p) : ℕ) : ℚ) := by
      push_cast
      rfl
    rw [hcast, ← hmfac]
    push_cast
    rfl
  rw [hleft, hright] at hprod
  have hXpos : (0 : ℚ) < (m ^ 2 : ℚ) := by positivity
  rw [le_div_iff₀ hXpos]
  simpa [mul_comm] using hprod

lemma totient_ratio_le_five_eighths {m : ℕ} (hm_pos : 0 < m)
    (heq : sigma 1 (m ^ 2) = m ^ 2 + Nat.totient (m ^ 2)) :
    (Nat.totient (m ^ 2) : ℚ) / (m ^ 2 : ℚ) ≤ 5 / 8 := by
  have hbound : (m ^ 2 + Nat.totient (m ^ 2)) * Nat.totient (m ^ 2) ≤ (m ^ 2) ^ 2 := by
    rw [← heq]
    exact OMA.R_oeis_a228947_R1_H3_R2.sigma_mul_totient_le_sq (m ^ 2)
  have hm2pos : 0 < m ^ 2 := pow_pos hm_pos 2
  have hXpos : (0 : ℚ) < (m ^ 2 : ℚ) := by exact_mod_cast hm2pos
  have h2q : ((m ^ 2 : ℚ) + (Nat.totient (m ^ 2) : ℚ)) * (Nat.totient (m ^ 2) : ℚ) ≤
      ((m ^ 2 : ℚ)) ^ 2 := by exact_mod_cast hbound
  by_contra hle
  push Not at hle
  have hφgt : (5 / 8) * (m ^ 2 : ℚ) < (Nat.totient (m ^ 2) : ℚ) :=
    (lt_div_iff₀ hXpos).mp hle
  have hsumgt : (13 / 8) * (m ^ 2 : ℚ) < (m ^ 2 : ℚ) + (Nat.totient (m ^ 2) : ℚ) := by
    linarith
  have hfive_pos : (0 : ℚ) < (5 / 8) * (m ^ 2 : ℚ) := by positivity
  have hsum_pos : (0 : ℚ) < (m ^ 2 : ℚ) + (Nat.totient (m ^ 2) : ℚ) := by positivity
  have hstep1 : ((5 / 8) * (m ^ 2 : ℚ)) * ((13 / 8) * (m ^ 2 : ℚ)) <
      ((5 / 8) * (m ^ 2 : ℚ)) * ((m ^ 2 : ℚ) + (Nat.totient (m ^ 2) : ℚ)) :=
    mul_lt_mul_of_pos_left hsumgt hfive_pos
  have hstep2 : ((5 / 8) * (m ^ 2 : ℚ)) * ((m ^ 2 : ℚ) + (Nat.totient (m ^ 2) : ℚ)) <
      (Nat.totient (m ^ 2) : ℚ) * ((m ^ 2 : ℚ) + (Nat.totient (m ^ 2) : ℚ)) :=
    mul_lt_mul_of_pos_right hφgt hsum_pos
  have hprodgt : ((13 / 8) * (m ^ 2 : ℚ)) * ((5 / 8) * (m ^ 2 : ℚ)) <
      ((m ^ 2 : ℚ) + (Nat.totient (m ^ 2) : ℚ)) * (Nat.totient (m ^ 2) : ℚ) := by
    have h := lt_trans hstep1 hstep2
    nlinarith [h]
  have hsq : (m ^ 2 : ℚ) ^ 2 <
      ((m ^ 2 : ℚ) + (Nat.totient (m ^ 2) : ℚ)) * (Nat.totient (m ^ 2) : ℚ) := by
    nlinarith [hprodgt, hXpos]
  linarith

lemma totient_ratio_eq_prod (m : ℕ) (hm0 : m ≠ 0) :
    (Nat.totient (m ^ 2) : ℚ) / (m ^ 2 : ℚ) =
      ∏ p ∈ m.primeFactors, (1 - (p : ℚ)⁻¹) := by
  have h2 : (2 : ℕ) ≠ 0 := by norm_num
  have hm2 : m ^ 2 ≠ 0 := pow_ne_zero 2 hm0
  have hXpos : (0 : ℚ) < (m ^ 2 : ℚ) := by positivity
  have htot : (Nat.totient (m ^ 2) : ℚ) =
      (m ^ 2 : ℚ) * ∏ p ∈ (m ^ 2).primeFactors, (1 - (p : ℚ)⁻¹) :=
    Nat.totient_eq_mul_prod_factors (m ^ 2)
  rw [htot, Nat.primeFactors_pow m h2]
  field_simp [ne_of_gt hXpos]

lemma prod_geometric_le_one_add_totient_ratio {m : ℕ} (hm0 : m ≠ 0)
    (heq : sigma 1 (m ^ 2) = m ^ 2 + Nat.totient (m ^ 2)) :
    ∏ p ∈ m.primeFactors, (1 + (p : ℚ)⁻¹ + ((p : ℚ)⁻¹) ^ 2) ≤
      1 + (Nat.totient (m ^ 2) : ℚ) / (m ^ 2 : ℚ) := by
  have h := prod_geometric_le_sigma_ratio m hm0
  have hm2 : m ^ 2 ≠ 0 := pow_ne_zero 2 hm0
  have hXpos : (0 : ℚ) < (m ^ 2 : ℚ) := by positivity
  have hratio : (sigma 1 (m ^ 2) : ℚ) / (m ^ 2 : ℚ) =
      1 + (Nat.totient (m ^ 2) : ℚ) / (m ^ 2 : ℚ) := by
    rw [heq]
    push_cast
    field_simp [ne_of_gt hXpos]
  rwa [hratio] at h

lemma prod_geometric_le_one_add_phi_product {m : ℕ} (hm0 : m ≠ 0)
    (heq : sigma 1 (m ^ 2) = m ^ 2 + Nat.totient (m ^ 2)) :
    ∏ p ∈ m.primeFactors, (1 + (p : ℚ)⁻¹ + ((p : ℚ)⁻¹) ^ 2) ≤
      1 + ∏ p ∈ m.primeFactors, (1 - (p : ℚ)⁻¹) := by
  rw [← totient_ratio_eq_prod m hm0]
  exact prod_geometric_le_one_add_totient_ratio hm0 heq

lemma prod_geometric_le_thirteen_eighths {m : ℕ} (hm_pos : 0 < m)
    (heq : sigma 1 (m ^ 2) = m ^ 2 + Nat.totient (m ^ 2)) :
    ∏ p ∈ m.primeFactors, (1 + (p : ℚ)⁻¹ + ((p : ℚ)⁻¹) ^ 2) ≤ 13 / 8 := by
  have h := prod_geometric_le_one_add_totient_ratio (ne_of_gt hm_pos) heq
  have hP := totient_ratio_le_five_eighths hm_pos heq
  linarith


theorem main : H1 → H2 → H3 → H4 → H5a → H5b → H6 → H7 → H8 → H9 → H10 → OMA.R_oeis_a228947_R1_H3_R2.H2 := by
  intro hh1 hh2 hh3 hh4 hh5a hh5b hh6 hh7 hh8 hh9 hh10 m hodd h5 heq
  by_cases h5m : 5 ∣ m
  · have hcond := five_dvd_imp_of_solution hodd h5m heq
    exact hh1 m hodd h5 h5m hcond heq
  · by_cases h7m : 7 ∣ m
    · have hcond := seven_dvd_imp_of_solution hodd h7m heq
      exact hh2 m hodd h5 h5m h7m hcond heq
    · by_cases h11m : 11 ∣ m
      · have hcond := eleven_dvd_imp_of_solution hodd h11m heq
        exact hh3 m hodd h5 h5m h7m h11m hcond heq
      · by_cases h3m : 3 ∣ m
        · have hcond3 := three_dvd_imp_of_solution hodd h3m heq
          by_cases h13m5 : 13 ∣ m
          · have hcond13 := thirteen_dvd_imp_of_solution hodd h13m5 heq
            exact hh5a m hodd h5 h3m h5m h7m h11m hcond3 h13m5 hcond13 heq
          · exact hh5b m hodd h5 h3m h5m h7m h11m hcond3 h13m5 heq
        · have hm0 : m ≠ 0 := by
            intro hz
            subst hz
            simp at h5
          have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
          have hge11 : ∀ p ∈ m.primeFactors, 11 ≤ p := by
            intro p hp
            exact OMA.R_oeis_a228947_R1_H3_R2.prime_ge_eleven hodd h3m h5m h7m hp
          by_cases h6 : 6 ≤ m.primeFactors.card
          · by_cases h13m : 13 ∣ m
            · have hcond := thirteen_dvd_imp_of_solution hodd h13m heq
              exact hh4 m hodd h6 h3m h5m h7m h11m h13m hcond heq
            · have hge17 : ∀ p ∈ m.primeFactors, 17 ≤ p := by
                intro p hp
                have h11p : 11 ≤ p := hge11 p hp
                have hdvd : p ∣ m := Nat.dvd_of_mem_primeFactors hp
                have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
                have hp_ne11 : p ≠ 11 := by
                  intro hpeq
                  exact h11m (hpeq ▸ hdvd)
                have hp_ne13 : p ≠ 13 := by
                  intro hpeq
                  exact h13m (hpeq ▸ hdvd)
                by_contra hlt
                have hpl : p < 17 := by omega
                interval_cases p
                · exact hp_ne11 rfl
                · norm_num at hpr
                · exact hp_ne13 rfl
                · norm_num at hpr
                · norm_num at hpr
                · norm_num at hpr
              by_cases h8 : 8 ≤ m.primeFactors.card
              · by_cases h17m : 17 ∣ m
                · have hcond := seventeen_dvd_imp_of_solution hodd h17m heq
                  exact hh6 m hodd h8 h3m h5m h7m h11m h13m h17m hcond heq
                · have hge19 : ∀ p ∈ m.primeFactors, 19 ≤ p := by
                    intro p hp
                    have h17p : 17 ≤ p := hge17 p hp
                    have hdvd : p ∣ m := Nat.dvd_of_mem_primeFactors hp
                    have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
                    have hp_ne17 : p ≠ 17 := by
                      intro hpeq
                      exact h17m (hpeq ▸ hdvd)
                    by_contra hlt
                    have hpl : p < 19 := by omega
                    interval_cases p
                    · exact hp_ne17 rfl
                    · norm_num at hpr
                  by_cases h9 : 9 ≤ m.primeFactors.card
                  · by_cases h19m : 19 ∣ m
                    · have hcond := nineteen_dvd_imp_of_solution hodd h19m heq
                      exact hh7 m hodd h9 h3m h5m h7m h11m h13m h17m h19m hcond heq
                    · have hge23 : ∀ p ∈ m.primeFactors, 23 ≤ p := by
                        intro p hp
                        have h19p : 19 ≤ p := hge19 p hp
                        have hdvd : p ∣ m := Nat.dvd_of_mem_primeFactors hp
                        have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
                        have hp_ne19 : p ≠ 19 := by
                          intro hpeq
                          exact h19m (hpeq ▸ hdvd)
                        by_contra hlt
                        have hpl : p < 23 := by omega
                        interval_cases p
                        · exact hp_ne19 rfl
                        · norm_num at hpr
                        · norm_num at hpr
                        · norm_num at hpr
                      by_cases h11card : 11 ≤ m.primeFactors.card
                      · by_cases h23m : 23 ∣ m
                        · have hcond := twentythree_dvd_imp_of_solution hodd h23m heq
                          exact hh8 m hodd h11card h3m h5m h7m h11m h13m h17m h19m h23m hcond heq
                        · have hge29 : ∀ p ∈ m.primeFactors, 29 ≤ p := by
                            intro p hp
                            have h23p : 23 ≤ p := hge23 p hp
                            have hdvd : p ∣ m := Nat.dvd_of_mem_primeFactors hp
                            have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
                            have hp_ne23 : p ≠ 23 := by
                              intro hpeq
                              exact h23m (hpeq ▸ hdvd)
                            by_contra hlt
                            have hpl : p < 29 := by omega
                            interval_cases p
                            · exact hp_ne23 rfl
                            · norm_num at hpr
                            · norm_num at hpr
                            · norm_num at hpr
                            · norm_num at hpr
                            · norm_num at hpr
                          by_cases h14card : 14 ≤ m.primeFactors.card
                          · by_cases h29m : 29 ∣ m
                            · have hcond := twentynine_dvd_imp_of_solution hodd h29m heq
                              exact hh9 m hodd h14card h3m h5m h7m h11m h13m h17m h19m h23m h29m hcond heq
                            · have hge31 : ∀ p ∈ m.primeFactors, 31 ≤ p := by
                                intro p hp
                                have h29p : 29 ≤ p := hge29 p hp
                                have hdvd : p ∣ m := Nat.dvd_of_mem_primeFactors hp
                                have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
                                have hp_ne29 : p ≠ 29 := by
                                  intro hpeq
                                  exact h29m (hpeq ▸ hdvd)
                                by_contra hlt
                                have hpl : p < 31 := by omega
                                interval_cases p
                                · exact hp_ne29 rfl
                                · norm_num at hpr
                              by_cases h15card : 15 ≤ m.primeFactors.card
                              · have hprod := prod_geometric_le_one_add_phi_product (ne_of_gt hm_pos) heq
                                exact hh10 m hodd h15card h3m h5m h7m h11m h13m h17m h19m h23m h29m hprod heq
                              · have hcard14 : m.primeFactors.card ≤ 14 := by omega
                                exact False.elim (no_card_le14_ge_thirtyone hm_pos hcard14 hge31 heq)
                          · have hcard13 : m.primeFactors.card ≤ 13 := by omega
                            exact False.elim (no_card_le13_ge_twentynine hm_pos hcard13 hge29 heq)
                      · have hcard10 : m.primeFactors.card ≤ 10 := by omega
                        exact False.elim (no_card_le10_ge_twentythree hm_pos hcard10 hge23 heq)
                  · have hcard8 : m.primeFactors.card ≤ 8 := by omega
                    exact False.elim (no_card_le8_ge_nineteen hm_pos hcard8 hge19 heq)
              · have hcard7 : m.primeFactors.card ≤ 7 := by omega
                exact False.elim (no_card_le7_ge_seventeen hm_pos hcard7 hge17 heq)
          · have hcard5 : m.primeFactors.card = 5 := by omega
            exact False.elim (no_card5_ge_eleven hm_pos hcard5 hge11 heq)

end OMA.R_oeis_a228947_R1_H3_R2_H2_R2









