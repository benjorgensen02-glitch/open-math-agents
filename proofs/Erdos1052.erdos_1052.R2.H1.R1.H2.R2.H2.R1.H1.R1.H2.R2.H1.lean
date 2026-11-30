import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H2_R1_H1_R1_H2_R2
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H1.R1.H2.R2.H2.R1.H1.R1.H2.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H1.R1.H2.R2.H2.R1.H1.R1.H2.R2
-- Credit: @benjorgensen02-glitch
-- Uses the merged lemmas sum_udiv_of_isUnitaryPerfect, sum_udiv_eq_prod and max_not_dvd_shift of reduction
-- Erdos1052.erdos_1052.R2 (credit: adammcarter for the divisor-sum lemmas; reduction credit: @ubuwaits).
-- The lemma odd_card_le below is copied, renamed, from the merged proof of step
-- Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R3.H2.R2.H2 by @b-ionut-r (pull request #68636).
-- The argument was first proposed by Gemini and checked in Lean here.

namespace OMA.Piece1052SupplierInvariants

theorem odd_card_le (n : ℕ) (hn : 0 < n)
    (h : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) :
    (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1 := by
  have h1 : ∏ _p ∈ n.primeFactors.erase 2, 2 ∣
      ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) := by
    refine Finset.prod_dvd_prod_of_dvd _ _ (fun p hp => ?_)
    rw [Finset.mem_erase] at hp
    have hpp := (Nat.mem_primeFactors.mp hp.2).1
    have hodd : Odd p := hpp.eq_two_or_odd'.resolve_left hp.1
    exact even_iff_two_dvd.mp (odd_one.add_odd hodd.pow)
  have h2 : ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) ∣
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) :=
    Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset _ _)
  rw [Finset.prod_const] at h1
  have h3 : 2 ^ (n.primeFactors.erase 2).card ∣ 2 * n := by
    rw [← h]
    exact h1.trans h2
  have h4 := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : 2 * n ≠ 0)).mp h3
  rw [Nat.factorization_mul (by norm_num) (by omega), Finsupp.add_apply,
    Nat.prime_two.factorization_self] at h4
  omega

end OMA.Piece1052SupplierInvariants

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H2_R1_H1_R1_H2_R2.H1 := by
  intro n hn
  dsimp only
  intro hS4 q hqR _ hq2fac _ hdisj
  obtain ⟨hpos, hs⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  have hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hpos.ne']
    exact hs
  set S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1) with hSdef
  set R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1) with hRdef
  have hunion : S ∪ R = n.primeFactors.erase 2 := by
    ext p
    simp only [hSdef, hRdef, Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
    tauto
  have hdj : Disjoint S R := by
    rw [Finset.disjoint_left]
    intro p hpS hpR
    exact (Finset.mem_filter.mp hpR).2.2 (Finset.mem_filter.mp hpS).2.2
  have hcard : S.card + R.card ≤ n.factorization 2 + 1 := by
    rw [← Finset.card_union_of_disjoint hdj, hunion]
    exact OMA.Piece1052SupplierInvariants.odd_card_le n hpos hprod
  have hR1 : 1 ≤ R.card := Finset.card_pos.mpr ⟨q, hqR⟩
  have ha4 : 4 ≤ n.factorization 2 := by omega
  refine ⟨⟨hcard, ha4⟩, ?_, ?_⟩
  · have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hm : S.max' hSne ∈ S := Finset.max'_mem S hSne
    refine ⟨S.max' hSne, hm, fun p hp => Finset.le_max' S p hp, ?_⟩
    have hSprime : ∀ r ∈ S, r.Prime ∧ r ≠ 2 := fun r hr =>
      ⟨Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1, (Finset.mem_filter.mp hr).2.1⟩
    have hnot := OMA.R_Erdos1052_erdos_1052_R2.max_not_dvd_shift hSne hSprime
    have h2mem : 2 ∈ n.primeFactors := by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff]
      omega
    have hSprod : ∏ p ∈ S, (1 + p ^ n.factorization p) = ∏ p ∈ S, (1 + p) :=
      Finset.prod_congr rfl (fun p hp => by rw [(Finset.mem_filter.mp hp).2.2, pow_one])
    have hsplit : (1 + 2 ^ n.factorization 2) *
        ((∏ p ∈ S, (1 + p)) * ∏ r ∈ R, (1 + r ^ n.factorization r)) = 2 * n := by
      rw [← hSprod, ← Finset.prod_union hdj, hunion,
        Finset.mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) h2mem]
      exact hprod
    have hdvd : S.max' hSne ∣ ((2 ^ n.factorization 2 + 1) * ∏ r ∈ R, (1 + r ^ n.factorization r)) *
        ∏ p ∈ S, (1 + p) := by
      have h1 : S.max' hSne ∣ 2 * n :=
        dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hm).1) 2
      rw [← hsplit] at h1
      have e : (1 + 2 ^ n.factorization 2) *
          ((∏ p ∈ S, (1 + p)) * ∏ r ∈ R, (1 + r ^ n.factorization r)) =
          ((2 ^ n.factorization 2 + 1) * ∏ r ∈ R, (1 + r ^ n.factorization r)) *
            ∏ p ∈ S, (1 + p) := by ring
      rwa [e] at h1
    exact ((hSprime _ hm).1.dvd_mul.mp hdvd).resolve_right hnot
  · rcases hdisj with ⟨p, hpS, hdv, hle⟩ | ⟨p₁, hp₁, p₂, hp₂, hlt, hd₁, hd₂, hle⟩
    · have hqp : q ∣ p + 1 :=
        (dvd_mul_of_dvd_right (dvd_pow_self q (by omega : n.factorization q ≠ 0)) 2).trans hdv
      have hmem : p ∈ S.filter (fun p => q ∣ p + 1) := Finset.mem_filter.mpr ⟨hpS, hqp⟩
      exact hle.trans (Finset.single_le_prod' (f := fun p : ℕ => p + 1) (fun i _ => by omega) hmem)
    · have hm₁ : p₁ ∈ S.filter (fun p => q ∣ p + 1) :=
        Finset.mem_filter.mpr ⟨hp₁, (dvd_mul_left q 2).trans hd₁⟩
      have hm₂ : p₂ ∈ S.filter (fun p => q ∣ p + 1) :=
        Finset.mem_filter.mpr ⟨hp₂, (dvd_mul_left q 2).trans hd₂⟩
      have hsub : ({p₁, p₂} : Finset ℕ) ⊆ S.filter (fun p => q ∣ p + 1) := by
        intro x hx
        rw [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hm₁
        · exact hm₂
      have hpair : (p₁ + 1) * (p₂ + 1) ≤ ∏ p ∈ S.filter (fun p => q ∣ p + 1), (p + 1) := by
        rw [← Finset.prod_pair (f := fun p : ℕ => p + 1) hlt.ne]
        exact Finset.prod_le_prod_of_subset_of_one_le' hsub (fun i _ _ => by omega)
      have h2q : 2 * q ≤ p₁ + 1 := Nat.le_of_dvd (by omega) hd₁
      refine le_trans ?_ hpair
      calc 2 * q ^ 2 ≤ (2 * q) * (4 * q) := by nlinarith
        _ ≤ (p₁ + 1) * (p₂ + 1) := Nat.mul_le_mul h2q hle
