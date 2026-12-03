import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3_H3_R1_H3_R1

/-!
# Reduction R1 of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R3.H2.R3.H3.R1.H3.R1.H1

Splits the step (the five simple primes 31, 61, 67, 127, 271 all divide `n`) into two parts, both under the
step's own hypotheses. H1 gives 31, 61 and 67. H2 gives 127 and 271, once H1's conclusion is available.
The main theorem proves that H1 and H2 together give the step.

Notes. Neither H1 nor H2 is proved in Lean here; both are open statements. The numbers below are paper checks
only, done with exact chain bounds on the best possible product over primes whose p + 1 is built from the
primes already forced into `n`.
The target product is 139/128 = 1.0859, from the base primes 3, 5, 7, 139 with v2(n) at least 20 and
v17(n) at least 4.
H1 was checked on paper with exact chain bounds. If one of 31, 61, 67 did not divide `n`, the best possible
product would be 1.0379 (omit 31), 1.0726 (omit 61), 1.0747 (omit 67), each below the target 1.0859.
H2 needs exact chains. Omitting 127 gives 1.0827 and omitting 271 gives 1.0850, again below the target, but
the margin for 271 is only about 0.09 percent, so crude bounds on the other chains do not suffice.
Credit: this split and its paper checks are by @benjorgensen02-glitch.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3_H3_R1_H3_R1_H1_R1

/-- The three primes 31, 61, 67 divide `n`. -/
def H1 : Prop := ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    5 ∣ n → 4 ∣ n.factorization 17 → 139 ∣ n → 20 ≤ padicValNat 2 n →
    31 ∣ n ∧ 61 ∣ n ∧ 67 ∣ n

/-- Given 31, 61, 67 dividing `n`: the two primes 127 and 271 divide `n`. -/
def H2 : Prop := ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    5 ∣ n → 4 ∣ n.factorization 17 → 139 ∣ n → 20 ≤ padicValNat 2 n →
    (31 ∣ n ∧ 61 ∣ n ∧ 67 ∣ n) →
    127 ∣ n ∧ 271 ∣ n

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3_H3_R1_H3_R1.H1 := by
  intro hA hB n hn hs h5 he h139 h20
  obtain ⟨h31, h61, h67⟩ := hA n hn hs h5 he h139 h20
  obtain ⟨h127, h271⟩ := hB n hn hs h5 he h139 h20 ⟨h31, h61, h67⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> assumption

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3_H3_R1_H3_R1_H1_R1
