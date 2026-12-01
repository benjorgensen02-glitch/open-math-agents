import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1

-- Splits one step into three parts: H2 (a large prime r in S), H1 (z is small and a simple prime q exists, given r)
-- and H3 (b is at least 4, given the other three). The main theorem only shows that H1, H2 and H3 imply the step.
-- The parts themselves are NOT yet proved in Lean here: H1 is claimed by hand only.
-- Credit: @benjorgensen02-glitch. Builds on the parent split and its authors.

/-!
# Reduction R1 of Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H3.R1.H2.R1.H3.R1.H1

Splits the four conclusions of the step. H2 gives the third conclusion (the large prime `r` of `S`,
the only member of `S` dividing `2^a + 1`). H1 shows that, given that, `z ≤ 12662` and the simple prime `q`
with `q + 1` in `{2z, 4z, 8z}` follow. H3 shows that, given the other three, `4 ≤ b`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1

/-- Given the large prime `r`: `z ≤ 12662` and the simple prime `q`. -/
def H1 : Prop :=
    ∀ z b : ℕ, ∀ (n : ℕ) (S : Finset ℕ),
    let a:=padicValNat 2 n
    z.Prime → 2622≤z → z<250100 → Erdos1052.IsUnitaryPerfect n →
    (∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) → z∈S → (∀p∈S,z≤p) → S.card≤20 →
    (∀p∈S,128≤p ∧ S.card+3≤p) →
    (∏p∈S,(((p:ℚ)+1)/((p:ℚ)-2-S.card)))≤2101/2097 →
    2501/2500<(∏p∈S,(1+5/(p:ℚ))) → 128∣a →
    (∀N : Finset ℕ,S⊆N → (∀p∈N,p.Prime ∧ 128≤p ∧ N.card+3≤p) →
      (∏p∈N,(((p:ℚ)+1)/((p:ℚ)-2-N.card)))≤2101/2097 →
      (∃p∈N,p∣2^a+1 ∧ p%3=2) ∧ ∀p∈N,p%3=2 → Even (n.factorization p)) →
    (∀q : ℕ,q.Prime → q∣n → q<1899 → q∈([2,3,5,7,19,31,223,991,1783] : List ℕ)) →
    (∀q∈([3,5,7,19,31,223,991,1783] : List ℕ),q∣n) →
    2≤S.card → 2≤b → b≤7 → ∀u : ℕ, Odd u → n.factorization z=2^b*u →
    let M:=(z^(2^b)+1)/2
    1<M → Odd M → M∣n → M.primeFactorsList.length<2^b →
    (∀p∈M.primeFactors,z<p ∧ orderOf (z:ZMod p)=2^(b+1) ∧ 2^(b+1)∣p-1 ∧
      (z^(n.factorization z)+1).factorization p=M.factorization p+u.factorization p ∧
      M.factorization p+u.factorization p≤n.factorization p) → S.card=2 →
    (∃r∈S, S=({z,r}:Finset ℕ) ∧ 974849≤r ∧ r%3=2 ∧ r∣2^a+1 ∧
        (∀x∈S,x∣2^a+1 ↔ x=r)) →
    (z≤12662 ∧
    (∃q∈n.primeFactors, n.factorization q=1 ∧
        (q+1=2*z ∨ q+1=4*z ∨ (z<3200 ∧ q+1=8*z)) ∧
        (z%3=1 → q+1=2*z ∨ (z<3200 ∧ q+1=8*z)) ∧
        (z%3=2 → q+1=4*z)))

/-- The large prime `r` of `S`. -/
def H2 : Prop :=
    ∀ z b : ℕ, ∀ (n : ℕ) (S : Finset ℕ),
    let a:=padicValNat 2 n
    z.Prime → 2622≤z → z<250100 → Erdos1052.IsUnitaryPerfect n →
    (∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) → z∈S → (∀p∈S,z≤p) → S.card≤20 →
    (∀p∈S,128≤p ∧ S.card+3≤p) →
    (∏p∈S,(((p:ℚ)+1)/((p:ℚ)-2-S.card)))≤2101/2097 →
    2501/2500<(∏p∈S,(1+5/(p:ℚ))) → 128∣a →
    (∀N : Finset ℕ,S⊆N → (∀p∈N,p.Prime ∧ 128≤p ∧ N.card+3≤p) →
      (∏p∈N,(((p:ℚ)+1)/((p:ℚ)-2-N.card)))≤2101/2097 →
      (∃p∈N,p∣2^a+1 ∧ p%3=2) ∧ ∀p∈N,p%3=2 → Even (n.factorization p)) →
    (∀q : ℕ,q.Prime → q∣n → q<1899 → q∈([2,3,5,7,19,31,223,991,1783] : List ℕ)) →
    (∀q∈([3,5,7,19,31,223,991,1783] : List ℕ),q∣n) →
    2≤S.card → 2≤b → b≤7 → ∀u : ℕ, Odd u → n.factorization z=2^b*u →
    let M:=(z^(2^b)+1)/2
    1<M → Odd M → M∣n → M.primeFactorsList.length<2^b →
    (∀p∈M.primeFactors,z<p ∧ orderOf (z:ZMod p)=2^(b+1) ∧ 2^(b+1)∣p-1 ∧
      (z^(n.factorization z)+1).factorization p=M.factorization p+u.factorization p ∧
      M.factorization p+u.factorization p≤n.factorization p) → S.card=2 →
    (∃r∈S, S=({z,r}:Finset ℕ) ∧ 974849≤r ∧ r%3=2 ∧ r∣2^a+1 ∧
        (∀x∈S,x∣2^a+1 ↔ x=r))

/-- Given the other three conclusions: `4 ≤ b`. -/
def H3 : Prop :=
    ∀ z b : ℕ, ∀ (n : ℕ) (S : Finset ℕ),
    let a:=padicValNat 2 n
    z.Prime → 2622≤z → z<250100 → Erdos1052.IsUnitaryPerfect n →
    (∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) → z∈S → (∀p∈S,z≤p) → S.card≤20 →
    (∀p∈S,128≤p ∧ S.card+3≤p) →
    (∏p∈S,(((p:ℚ)+1)/((p:ℚ)-2-S.card)))≤2101/2097 →
    2501/2500<(∏p∈S,(1+5/(p:ℚ))) → 128∣a →
    (∀N : Finset ℕ,S⊆N → (∀p∈N,p.Prime ∧ 128≤p ∧ N.card+3≤p) →
      (∏p∈N,(((p:ℚ)+1)/((p:ℚ)-2-N.card)))≤2101/2097 →
      (∃p∈N,p∣2^a+1 ∧ p%3=2) ∧ ∀p∈N,p%3=2 → Even (n.factorization p)) →
    (∀q : ℕ,q.Prime → q∣n → q<1899 → q∈([2,3,5,7,19,31,223,991,1783] : List ℕ)) →
    (∀q∈([3,5,7,19,31,223,991,1783] : List ℕ),q∣n) →
    2≤S.card → 2≤b → b≤7 → ∀u : ℕ, Odd u → n.factorization z=2^b*u →
    let M:=(z^(2^b)+1)/2
    1<M → Odd M → M∣n → M.primeFactorsList.length<2^b →
    (∀p∈M.primeFactors,z<p ∧ orderOf (z:ZMod p)=2^(b+1) ∧ 2^(b+1)∣p-1 ∧
      (z^(n.factorization z)+1).factorization p=M.factorization p+u.factorization p ∧
      M.factorization p+u.factorization p≤n.factorization p) → S.card=2 →
    (z≤12662 ∧
    (∃r∈S, S=({z,r}:Finset ℕ) ∧ 974849≤r ∧ r%3=2 ∧ r∣2^a+1 ∧
        (∀x∈S,x∣2^a+1 ↔ x=r)) ∧
    (∃q∈n.primeFactors, n.factorization q=1 ∧
        (q+1=2*z ∨ q+1=4*z ∨ (z<3200 ∧ q+1=8*z)) ∧
        (z%3=1 → q+1=2*z ∨ (z<3200 ∧ q+1=8*z)) ∧
        (z%3=2 → q+1=4*z))) → 4≤b

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1.H1 := by
  intro hB hA hC z b n S
  have a1 := hA z b n S
  have b1 := hB z b n S
  have c1 := hC z b n S
  dsimp only at a1 b1 c1 ⊢
  intro h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 u ou eu h19 h20 h21 h22 h23 h24
  have c3 := a1 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 u ou eu h19 h20 h21 h22 h23 h24
  have c24 := b1 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 u ou eu h19 h20 h21 h22 h23 h24 c3
  have c1' := c1 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 u ou eu h19 h20 h21 h22 h23 h24 ⟨c24.1, c3, c24.2⟩
  exact ⟨c1', c24.1, c3, c24.2⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1
