import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R6_H2_R1_H2_R1_H1_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R6.H2.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R6.H2.R1.H2.R1.H1.R1
-- Credit: @benjorgensen02-glitch
-- Take p in S such that no member of S divides 1 + p and the odd part of 1 + p is not 1. That odd
-- part is at least 3. The product of these odd parts divides the left side of the balance
-- equation, and it is coprime to 2 and to every member of S, so it divides c.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H2_R1_H2_R1_H1_R1.H1 := by
  intro a c u S hc hS hbal
  have key : ∀ T : Finset ℕ,
      (∀ p ∈ T, p ∈ S ∧ (∀ r ∈ S, ¬r ∣ 1+p) ∧ ordCompl[2] (1+p) ≠ 1) → 3 ^ T.card ≤ c := ?_
  · exact key _ (fun p hp => Finset.mem_filter.mp hp)
  intro T hT
  have h3 : ∀ p ∈ T, 3 ≤ ordCompl[2] (1+p) := by
    intro p hp
    obtain ⟨_, _, h1⟩ := hT p hp
    have hne : 1+p ≠ 0 := by omega
    have hpos : 0 < ordCompl[2] (1+p) := Nat.ordCompl_pos 2 hne
    have hodd : ¬ 2 ∣ ordCompl[2] (1+p) := Nat.not_dvd_ordCompl Nat.prime_two hne
    omega
  have hco : Nat.Coprime (∏ p ∈ T, ordCompl[2] (1+p)) (2^(a+1) * ∏ r ∈ S, r) := by
    refine Nat.Coprime.prod_left (fun p hp => ?_)
    obtain ⟨_, hfree, _⟩ := hT p hp
    have hne : 1+p ≠ 0 := by omega
    refine Nat.Coprime.mul_right ?_ ?_
    · exact Nat.Coprime.pow_right _ (Nat.coprime_ordCompl Nat.prime_two hne).symm
    · refine Nat.Coprime.prod_right (fun r hr => ?_)
      exact ((hS r hr).coprime_iff_not_dvd.mpr
        (fun h => hfree r hr (h.trans (Nat.ordCompl_dvd _ _)))).symm
  have hdvd : (∏ p ∈ T, ordCompl[2] (1+p)) ∣ (2^(a+1) * ∏ r ∈ S, r) * c := by
    have h1 : (∏ p ∈ T, ordCompl[2] (1+p)) ∣ ∏ p ∈ S, (1+p) :=
      (Finset.prod_dvd_prod_of_dvd _ _ (fun p _ => Nat.ordCompl_dvd _ _)).trans
        (Finset.prod_dvd_prod_of_subset _ _ _ (fun p hp => (hT p hp).1))
    have h2 := h1.trans (dvd_mul_left _ u)
    rw [hbal] at h2
    have e : 2*(2^a*c)*(∏ p ∈ S,p) = (2^(a+1) * ∏ r ∈ S, r) * c := by ring
    rwa [e] at h2
  refine le_trans ?_ (Nat.le_of_dvd hc (hco.dvd_of_dvd_mul_left hdvd))
  rw [← Finset.prod_const]
  exact Finset.prod_le_prod' h3
