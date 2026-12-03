import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R3
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R2.H2.R1.H2.R1.H2.R3.H2
-- Write g q = (q+1)/q and h q = (q+1)/(q-1).  Every q in Q is supplied by 2^m+1 or by
-- a single q' in Q with q dividing q'+1.  Declaring 47 not to be a parent, the
-- map q' to its parent is injective, and the product of g over Q telescopes to at most
-- (48/47) times the product of h over the roots (q with no parent).  A root r has
-- r+1 = 2^a 3^b 19^c (or 47 divides r+1, forcing r >= 281).  The 3-adic and 19-adic
-- budgets of the balance give b+c summing to at most 5 over the roots, a root with
-- b+c >= 1 has 2/(r-1) <= (b+c)/70, and the Mersenne roots 127 and 2^a-1 with a >= 13
-- add up to little.  So the product of (q+1)/q over Q stays below 1.1291, but the
-- balance forces it above 1.1316 since 2^m is huge.

namespace OMAS7aux

private lemma pd_3_19_257 {p : ℕ} (pp : p.Prime) (h : p ∣ 1186569) :
    p = 3 ∨ p = 19 ∨ p = 257 := by
  have e : (1186569 : ℕ) = 3 ^ 5 * 19 * 257 := by norm_num
  rw [e] at h
  rcases (Nat.Prime.dvd_mul pp).mp h with h | h
  · rcases (Nat.Prime.dvd_mul pp).mp h with h | h
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_three).mp (pp.dvd_of_dvd_pow h))
    · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq pp (by norm_num)).mp h))
  · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq pp (by norm_num)).mp h))

private lemma prime_dvd_rhs {Q : Finset ℕ} (hQ : ∀ q ∈ Q, q.Prime) (m : ℕ) {p : ℕ}
    (pp : p.Prime) (h : p ∣ 2 ^ (m + 1) * 1186569 * ∏ q ∈ Q, q) :
    p = 2 ∨ p = 3 ∨ p = 19 ∨ p = 257 ∨ p ∈ Q := by
  rcases (Nat.Prime.dvd_mul pp).mp h with h1 | h1
  · rcases (Nat.Prime.dvd_mul pp).mp h1 with h2 | h2
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp (pp.dvd_of_dvd_pow h2))
    · rcases pd_3_19_257 pp h2 with h3 | h3 | h3
      · exact Or.inr (Or.inl h3)
      · exact Or.inr (Or.inr (Or.inl h3))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
  · obtain ⟨q, hq, hd⟩ := (Prime.dvd_finset_prod_iff pp.prime (fun q => q)).mp h1
    have := (Nat.prime_dvd_prime_iff_eq pp (hQ q hq)).mp hd
    refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
    rw [this]
    exact hq

private lemma not_dvd_prod {Q : Finset ℕ} (hQ : ∀ q ∈ Q, q.Prime) (m : ℕ) {p : ℕ}
    (pp : p.Prime) (hp2 : p ≠ 2) (hpQ : p ∉ Q) {u : ℕ} (hu : ¬ p ∣ u) :
    ¬ p ∣ 2 ^ (m + 1) * u * ∏ q ∈ Q, q := by
  intro h
  rcases (Nat.Prime.dvd_mul pp).mp h with h1 | h1
  · rcases (Nat.Prime.dvd_mul pp).mp h1 with h2 | h2
    · exact hp2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp (pp.dvd_of_dvd_pow h2))
    · exact hu h2
  · obtain ⟨q, hq, hd⟩ := (Prime.dvd_finset_prod_iff pp.prime (fun q => q)).mp h1
    have := (Nat.prime_dvd_prime_iff_eq pp (hQ q hq)).mp hd
    apply hpQ
    rw [this]
    exact hq

private lemma exp_le {p k e K : ℕ} (pp : p.Prime) (hK : ¬ p ∣ K)
    (h : p ^ k ∣ p ^ e * K) : k ≤ e := by
  by_contra hlt
  push_neg at hlt
  have h1 : p ^ (e + 1) ∣ p ^ e * K := (pow_dvd_pow p hlt).trans h
  rw [pow_succ] at h1
  exact hK (Nat.dvd_of_mul_dvd_mul_left (pow_pos pp.pos e) h1)

private lemma fac3 {n : ℕ} (hn : n ≠ 0)
    (hs : ∀ p : ℕ, p.Prime → p ∣ n → p = 2 ∨ p = 3 ∨ p = 19) :
    n = 2 ^ n.factorization 2 * 3 ^ n.factorization 3 * 19 ^ n.factorization 19 := by
  have hsub : n.factorization.support ⊆ ({2, 3, 19} : Finset ℕ) := by
    intro p hp
    rw [Nat.support_factorization] at hp
    have := hs p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact this
  have h := Nat.factorization_prod_pow_eq_self hn
  rw [Finsupp.prod_of_support_subset _ hsub (fun p k => p ^ k) (by intro p _; simp)] at h
  rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_singleton] at h
  rw [mul_assoc]
  exact h.symm

private lemma pt {r a b c : ℕ} (hp : r.Prime) (hr : 48 ≤ r) (h127 : r ≠ 127)
    (hn : r + 1 = 2 ^ a * 3 ^ b * 19 ^ c) :
    140 ≤ (b + c) * (r - 1) ∨ (b + c = 0 ∧ 13 ≤ a) := by
  have dv : ∀ p : ℕ, p.Prime → p < r → ¬ p ∣ r := fun p pp hlt h => by
    have := (Nat.prime_dvd_prime_iff_eq pp hp).mp h
    omega
  have d2 := dv 2 (by norm_num) (by omega)
  have d3 := dv 3 (by norm_num) (by omega)
  have d5 := dv 5 (by norm_num) (by omega)
  have d7 := dv 7 (by norm_num) (by omega)
  have d11 := dv 11 (by norm_num) (by omega)
  have d13 := dv 13 (by norm_num) (by omega)
  have d17 := dv 17 (by norm_num) (by omega)
  have d19 := dv 19 (by norm_num) (by omega)
  have d23 := dv 23 (by norm_num) (by omega)
  by_cases hbc : b + c = 0
  · right
    refine ⟨hbc, ?_⟩
    have hb : b = 0 := by omega
    have hc : c = 0 := by omega
    subst hb
    subst hc
    by_contra hlt
    push_neg at hlt
    interval_cases a <;> simp at hn <;> omega
  · left
    by_cases hge3 : 3 ≤ b + c
    · have h47 : 47 ≤ r - 1 := by omega
      calc 140 ≤ 3 * 47 := by norm_num
        _ ≤ (b + c) * (r - 1) := Nat.mul_le_mul hge3 h47
    · have hb : b ≤ 2 := by omega
      have hc : c ≤ 2 := by omega
      by_cases ha : 7 ≤ a
      · have h128 : 128 ≤ 2 ^ a := by
          calc 128 = 2 ^ 7 := by norm_num
            _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
        generalize 2 ^ a = t at hn h128
        interval_cases b <;> interval_cases c <;> omega
      · have ha' : a < 7 := by omega
        interval_cases a <;> interval_cases b <;> interval_cases c <;> omega

private lemma tail2 (K : Finset ℕ) (hK : ∀ a ∈ K, 13 ≤ a) :
    ∑ a ∈ K, 1 / (2 : ℚ) ^ (a - 2) ≤ 1 / 1024 := by
  have geo : ∀ n : ℕ, ∑ i ∈ Finset.range n, (1 / 2 : ℚ) ^ i = 2 - 2 * (1 / 2) ^ n := by
    intro n
    induction n with
    | zero => norm_num
    | succ k ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  have hsub : K ⊆ Finset.Ico 13 (K.sup id + 1) := fun a ha =>
    Finset.mem_Ico.mpr ⟨hK a ha, Nat.lt_succ_of_le (Finset.le_sup (f := id) ha)⟩
  calc ∑ a ∈ K, 1 / (2 : ℚ) ^ (a - 2)
      ≤ ∑ a ∈ Finset.Ico 13 (K.sup id + 1), 1 / (2 : ℚ) ^ (a - 2) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = ∑ i ∈ Finset.range (K.sup id + 1 - 13), 1 / (2 : ℚ) ^ (13 + i - 2) :=
        Finset.sum_Ico_eq_sum_range _ _ _
    _ = (1 / 2) ^ 11 * ∑ i ∈ Finset.range (K.sup id + 1 - 13), (1 / 2 : ℚ) ^ i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        have e : 13 + i - 2 = 11 + i := by omega
        rw [e, pow_add, one_div_pow, one_div_pow, one_div_mul_one_div]
    _ ≤ (1 / 2) ^ 11 * 2 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [geo]
        have : (0 : ℚ) ≤ 2 * (1 / 2) ^ (K.sup id + 1 - 13) := by positivity
        linarith
    _ = 1 / 1024 := by norm_num

private lemma prod_one_add_le (x : ℕ → ℚ) : ∀ S : Finset ℕ, (∀ r ∈ S, 0 ≤ x r) →
    ∑ r ∈ S, x r < 1 →
    (∏ r ∈ S, (1 + x r)) * (1 - ∑ r ∈ S, x r) ≤ 1 ∧ 1 ≤ ∏ r ∈ S, (1 + x r) := by
  intro S
  refine Finset.induction_on S ?_ ?_
  · intro _ _
    simp
  · intro a S ha ih hx hs
    have hxa : 0 ≤ x a := hx a (Finset.mem_insert_self a S)
    have hxS : ∀ r ∈ S, 0 ≤ x r := fun r hr => hx r (Finset.mem_insert_of_mem hr)
    rw [Finset.sum_insert ha] at hs
    have hsS : 0 ≤ ∑ r ∈ S, x r := Finset.sum_nonneg hxS
    obtain ⟨ih1, ih2⟩ := ih hxS (by linarith)
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    generalize ∏ r ∈ S, (1 + x r) = P at ih1 ih2 ⊢
    generalize ∑ r ∈ S, x r = T at ih1 hs hsS ⊢
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left ih1 (by linarith : (0 : ℚ) ≤ 1 + x a),
        mul_le_mul_of_nonneg_left ih2 (mul_nonneg hxa (by linarith : (0 : ℚ) ≤ 1 + x a)),
        sq_nonneg (x a)]
    · nlinarith [mul_nonneg hxa (by linarith : (0 : ℚ) ≤ P)]

private lemma alg (G A B Y H F U T Rr : ℚ) (h1 : A * B = G) (h2 : B = Y) (h3 : Y * H ≤ F)
    (h4 : A ≤ 48 / 47 * U) (h5 : U * F = T) (h6 : Rr * H = T) (hA : 0 ≤ A) (hF : 0 ≤ F)
    (hH : 0 < H) : G ≤ 48 / 47 * Rr := by
  have : G * H ≤ (48 / 47 * Rr) * H := by
    calc G * H = A * (Y * H) := by rw [← h1, h2]; ring
      _ ≤ A * F := mul_le_mul_of_nonneg_left h3 hA
      _ ≤ (48 / 47 * U) * F := mul_le_mul_of_nonneg_right h4 hF
      _ = 48 / 47 * (U * F) := by ring
      _ = 48 / 47 * T := by rw [h5]
      _ = (48 / 47 * Rr) * H := by rw [← h6]; ring
  exact le_of_mul_le_mul_right this hH

private lemma telescope (Q N : Finset ℕ) (f : ℕ → ℕ)
    (h47 : 47 ∈ Q) (hge : ∀ q ∈ Q, 47 ≤ q)
    (hNQ : N ⊆ Q.erase 47)
    (hf : ∀ c ∈ N, f c ∈ Q.erase 47 ∧ 2 * f c ≤ c + 1)
    (hinj : Set.InjOn f (N : Set ℕ)) :
    (∏ q ∈ Q, (((q : ℚ) + 1) / q)) ≤
      (48 / 47) * ∏ r ∈ (Q.erase 47) \ N, (((r : ℚ) + 1) / ((r : ℚ) - 1)) := by
  classical
  have hq1 : ∀ q ∈ Q, (47 : ℚ) ≤ q := fun q hq => by exact_mod_cast hge q hq
  have hgpos : ∀ q ∈ Q, 0 < ((q : ℚ) + 1) / q := fun q hq => by
    have := hq1 q hq
    exact div_pos (by linarith) (by linarith)
  have hhpos : ∀ q ∈ Q, 0 < ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq => by
    have := hq1 q hq
    exact div_pos (by linarith) (by linarith)
  have hsubQ : Q.erase 47 ⊆ Q := Finset.erase_subset _ _
  have hfN : N.image f ⊆ Q.erase 47 := by
    intro p hp
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hp
    exact (hf c hc).1
  have h47N : (47 : ℕ) ∉ N.image f := fun h => by
    have := hfN h
    simp at this
  have key : ∀ c ∈ N, (((f c : ℚ) + 1) / (f c : ℚ)) * (((c : ℚ) + 1) / ((c : ℚ) - 1))
      ≤ ((f c : ℚ) + 1) / ((f c : ℚ) - 1) := by
    intro c hc
    have hpQ : f c ∈ Q := hsubQ (hf c hc).1
    have hcQ : c ∈ Q := hsubQ (hNQ hc)
    have a1 := hq1 _ hpQ
    have a2 := hq1 _ hcQ
    have a3 : (2 : ℚ) * f c ≤ c + 1 := by exact_mod_cast (hf c hc).2
    rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by linarith)]
    nlinarith [mul_nonneg (by linarith : (0 : ℚ) ≤ (f c : ℚ) + 1)
      (by linarith : (0 : ℚ) ≤ (c : ℚ) + 1 - 2 * f c)]
  have e1 : (∏ q ∈ Q \ N.image f, (((q : ℚ) + 1) / q)) *
      ∏ p ∈ N.image f, (((p : ℚ) + 1) / p) = ∏ q ∈ Q, (((q : ℚ) + 1) / q) :=
    Finset.prod_sdiff (hfN.trans hsubQ)
  have e2 : ∏ p ∈ N.image f, (((p : ℚ) + 1) / p) =
      ∏ c ∈ N, (((f c : ℚ) + 1) / (f c : ℚ)) := Finset.prod_image hinj
  have e3 : (∏ c ∈ N, (((f c : ℚ) + 1) / (f c : ℚ))) *
      ∏ c ∈ N, (((c : ℚ) + 1) / ((c : ℚ) - 1)) ≤
      ∏ p ∈ N.image f, (((p : ℚ) + 1) / ((p : ℚ) - 1)) := by
    rw [← Finset.prod_mul_distrib, Finset.prod_image hinj]
    exact Finset.prod_le_prod (fun c hc => (mul_pos (hgpos _ (hsubQ (hf c hc).1))
      (hhpos _ (hsubQ (hNQ hc)))).le) key
  have h47m : (47 : ℕ) ∈ Q \ N.image f := Finset.mem_sdiff.mpr ⟨h47, h47N⟩
  have e4 : ∏ q ∈ Q \ N.image f, (((q : ℚ) + 1) / q) ≤
      (48 / 47) * ∏ q ∈ (Q \ N.image f).erase 47, (((q : ℚ) + 1) / ((q : ℚ) - 1)) := by
    rw [← Finset.mul_prod_erase (Q \ N.image f) (fun q => (((q : ℚ) + 1) / q)) h47m]
    have hmem : ∀ q ∈ (Q \ N.image f).erase 47, q ∈ Q := fun q hq =>
      (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hq)).1
    apply mul_le_mul (by norm_num) _ (Finset.prod_nonneg (fun q hq => (hgpos q (hmem q hq)).le))
      (by norm_num)
    refine Finset.prod_le_prod (fun q hq => (hgpos q (hmem q hq)).le) (fun q hq => ?_)
    have := hq1 q (hmem q hq)
    exact div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
  have e5 : (∏ q ∈ (Q \ N.image f).erase 47, (((q : ℚ) + 1) / ((q : ℚ) - 1))) *
      ∏ p ∈ N.image f, (((p : ℚ) + 1) / ((p : ℚ) - 1)) =
      ∏ q ∈ Q.erase 47, (((q : ℚ) + 1) / ((q : ℚ) - 1)) := by
    rw [← Finset.erase_sdiff_comm]
    exact Finset.prod_sdiff hfN
  have e6 : (∏ r ∈ (Q.erase 47) \ N, (((r : ℚ) + 1) / ((r : ℚ) - 1))) *
      ∏ c ∈ N, (((c : ℚ) + 1) / ((c : ℚ) - 1)) =
      ∏ q ∈ Q.erase 47, (((q : ℚ) + 1) / ((q : ℚ) - 1)) := Finset.prod_sdiff hNQ
  exact alg _ _ _ _ _ _ _ _ _ e1 e2 e3 e4 e5 e6
    (Finset.prod_nonneg (fun q hq => (hgpos q (Finset.mem_sdiff.mp hq).1).le))
    (Finset.prod_nonneg (fun q hq => (hhpos q (hsubQ (hfN hq))).le))
    (Finset.prod_pos (fun c hc => hhpos c (hsubQ (hNQ hc))))

end OMAS7aux

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R3.H2 := by
  classical
  intro m Q hm hm16 hq hbal h47 hge
  have hprime : ∀ q ∈ Q, q.Prime := fun q h => (hq q h).1
  have hne2 : ∀ q ∈ Q, q ≠ 2 := fun q h => (hq q h).2.1
  have hne3 : ∀ q ∈ Q, q ≠ 3 := fun q h => (hq q h).2.2.1
  have hne19 : ∀ q ∈ Q, q ≠ 19 := fun q h e => (hq q h).2.2.2 (by simp [e])
  have hne257 : ∀ q ∈ Q, q ≠ 257 := fun q h e => (hq q h).2.2.2 (by simp [e])
  have h3Q : 3 ∉ Q := fun h => hne3 3 h rfl
  have h19Q : 19 ∉ Q := fun h => hne19 19 h rfl
  have h257Q : 257 ∉ Q := fun h => hne257 257 h rfl
  have hsubQ : Q.erase 47 ⊆ Q := Finset.erase_subset _ _
  have hd257 : 257 ∣ 2 ^ m + 1 := by
    obtain ⟨k, hk⟩ : ∃ k, m = 16 * k + 8 := ⟨m / 16, by omega⟩
    have hm' : m = 8 * (2 * k + 1) := by omega
    have e : 2 ^ m + 1 = (2 ^ 8) ^ (2 * k + 1) + 1 ^ (2 * k + 1) := by
      rw [hm', pow_mul, one_pow]
    rw [e]
    have h := Odd.nat_add_dvd_pow_add_pow (2 ^ 8) 1 (odd_two_mul_add_one k)
    have h2 : (2 ^ 8 + 1 : ℕ) = 257 := by norm_num
    rwa [h2] at h
  obtain ⟨Pn, hPn⟩ : ∃ Pn : ℕ, Pn = ∏ q ∈ Q, (q + 1) := ⟨_, rfl⟩
  obtain ⟨Pd, hPd⟩ : ∃ Pd : ℕ, Pd = ∏ q ∈ Q, q := ⟨_, rfl⟩
  rw [← hPn, ← hPd] at hbal
  have hnd1186569 : ∀ p ∈ Q, ¬ p ∣ 1186569 := by
    intro p hp h
    rcases OMAS7aux.pd_3_19_257 (hprime p hp) h with e | e | e
    · exact hne3 p hp e
    · exact hne19 p hp e
    · exact hne257 p hp e
  -- at most one q in Q has p dividing q+1
  have hU : ∀ p ∈ Q, ∀ q ∈ Q, ∀ q' ∈ Q, p ∣ q + 1 → p ∣ q' + 1 → q = q' := by
    intro p hp q hqQ q' hq'Q h1 h2
    by_contra hne
    have hmem : q' ∈ Q.erase q := Finset.mem_erase.mpr ⟨fun e => hne e.symm, hq'Q⟩
    have e1 : (q + 1) * ∏ x ∈ Q.erase q, (x + 1) = ∏ x ∈ Q, (x + 1) :=
      Finset.mul_prod_erase Q (fun x => x + 1) hqQ
    have e1' : (q' + 1) * ∏ x ∈ (Q.erase q).erase q', (x + 1) = ∏ x ∈ Q.erase q, (x + 1) :=
      Finset.mul_prod_erase (Q.erase q) (fun x => x + 1) hmem
    have hdv1 : p * p ∣ Pn := by
      rw [hPn, ← e1, ← e1']
      exact (mul_dvd_mul h1 h2).trans ⟨∏ x ∈ (Q.erase q).erase q', (x + 1), by ring⟩
    have hdv2 : p * p ∣ 2 ^ (m + 1) * 1186569 * Pd := by
      rw [← hbal]
      exact hdv1.trans (dvd_mul_left Pn _)
    have e2 : p * ∏ x ∈ Q.erase p, x = Pd := by
      rw [hPd]
      exact Finset.mul_prod_erase Q (fun x => x) hp
    rw [← e2] at hdv2
    have hdv3 : p * p ∣ p * (2 ^ (m + 1) * 1186569 * ∏ x ∈ Q.erase p, x) := by
      have : 2 ^ (m + 1) * 1186569 * (p * ∏ x ∈ Q.erase p, x) =
          p * (2 ^ (m + 1) * 1186569 * ∏ x ∈ Q.erase p, x) := by ring
      rwa [this] at hdv2
    have hdv4 := Nat.dvd_of_mul_dvd_mul_left (hprime p hp).pos hdv3
    exact OMAS7aux.not_dvd_prod (fun x hx => hprime x (Finset.mem_of_mem_erase hx)) m
      (hprime p hp) (hne2 p hp) (by simp) (hnd1186569 p hp) hdv4
  -- 257 never divides q+1
  have hS : ∀ q ∈ Q, ¬ 257 ∣ q + 1 := by
    intro q hqQ h
    have hp257 : Nat.Prime 257 := by norm_num
    have a2 : 257 ∣ Pn := by
      rw [hPn]
      exact h.trans (Finset.dvd_prod_of_mem (fun x => x + 1) hqQ)
    have h1 : 257 * 257 ∣ (2 ^ m + 1) * 2097152 * Pn := by
      have := mul_dvd_mul hd257 a2
      exact this.trans ⟨2097152, by ring⟩
    rw [hbal] at h1
    have e : 2 ^ (m + 1) * 1186569 * Pd = 257 * (2 ^ (m + 1) * 4617 * Pd) := by ring
    rw [e] at h1
    have h2 : 257 ∣ 2 ^ (m + 1) * 4617 * Pd := Nat.dvd_of_mul_dvd_mul_left (by norm_num) h1
    rw [hPd] at h2
    exact OMAS7aux.not_dvd_prod hprime m hp257 (by norm_num) h257Q (by norm_num) h2
  -- the set N of non-roots, parent map f
  obtain ⟨N, hN⟩ : ∃ N : Finset ℕ,
      N = Q.filter (fun q => ∃ p ∈ Q.erase 47, p ∣ q + 1) := ⟨_, rfl⟩
  have hNQ : N ⊆ Q.erase 47 := by
    intro c hc
    rw [hN, Finset.mem_filter] at hc
    obtain ⟨hcQ, p, hp, hd⟩ := hc
    rw [Finset.mem_erase]
    refine ⟨?_, hcQ⟩
    rintro rfl
    have hpQ := Finset.mem_erase.mp hp
    have hp47 := hge p hpQ.2
    have hle : p ≤ 47 + 1 := Nat.le_of_dvd (by norm_num) hd
    have hp48 : p = 48 := by
      have := hpQ.1
      omega
    have hpp := hprime p hpQ.2
    rw [hp48] at hpp
    norm_num at hpp
  have hex : ∀ c ∈ N, ∃ p, p ∈ Q.erase 47 ∧ p ∣ c + 1 := by
    intro c hc
    rw [hN, Finset.mem_filter] at hc
    exact hc.2
  choose! f hf using hex
  have hf2 : ∀ c ∈ N, f c ∈ Q.erase 47 ∧ 2 * f c ≤ c + 1 := by
    intro c hc
    refine ⟨(hf c hc).1, ?_⟩
    have hcQ : c ∈ Q := Finset.mem_of_mem_erase (hNQ hc)
    have hpQ : f c ∈ Q := Finset.mem_of_mem_erase (hf c hc).1
    obtain ⟨t, ht⟩ := (hf c hc).2
    have hcodd : Odd c := (hprime c hcQ).eq_two_or_odd'.resolve_left (hne2 c hcQ)
    have hpodd : Odd (f c) := (hprime _ hpQ).eq_two_or_odd'.resolve_left (hne2 _ hpQ)
    have hev : Even (c + 1) := hcodd.add_one
    rw [ht] at hev
    have het : Even t := (Nat.even_mul.mp hev).resolve_left (Nat.not_even_iff_odd.mpr hpodd)
    obtain ⟨s, hs⟩ := het
    have ht0 : t ≠ 0 := by
      rintro rfl
      simp at ht
    have ht2 : 2 ≤ t := by omega
    calc 2 * f c = f c * 2 := mul_comm _ _
      _ ≤ f c * t := Nat.mul_le_mul_left (f c) ht2
      _ = c + 1 := ht.symm
  have hinj : Set.InjOn f (N : Set ℕ) := by
    intro c1 hc1 c2 hc2 he
    have hc1' : c1 ∈ N := hc1
    have hc2' : c2 ∈ N := hc2
    have d1 := (hf c1 hc1').2
    have d2 := (hf c2 hc2').2
    rw [← he] at d2
    exact hU (f c1) (Finset.mem_of_mem_erase (hf c1 hc1').1) c1
      (Finset.mem_of_mem_erase (hNQ hc1')) c2 (Finset.mem_of_mem_erase (hNQ hc2')) d1 d2
  have htel := OMAS7aux.telescope Q N f h47 hge hNQ hf2 hinj
  obtain ⟨R, hR⟩ : ∃ R : Finset ℕ, R = (Q.erase 47) \ N := ⟨_, rfl⟩
  rw [← hR] at htel
  have hRmem : ∀ r ∈ R, r ∈ Q ∧ r ≠ 47 ∧ ∀ p ∈ Q.erase 47, ¬ p ∣ r + 1 := by
    intro r hr
    rw [hR, Finset.mem_sdiff, Finset.mem_erase] at hr
    obtain ⟨⟨hne, hrQ⟩, hrN⟩ := hr
    refine ⟨hrQ, hne, fun p hp hd => hrN ?_⟩
    rw [hN, Finset.mem_filter]
    exact ⟨hrQ, p, hp, hd⟩
  have hRsub : R ⊆ Q.erase 47 := by
    rw [hR]
    exact Finset.sdiff_subset
  have h47R : 47 ∉ R := fun h => (Finset.mem_erase.mp (hRsub h)).1 rfl
  -- prime support of r+1 for roots r not divisible by 47
  have hsupp : ∀ r ∈ R, ¬ 47 ∣ r + 1 → ∀ p : ℕ, p.Prime → p ∣ r + 1 →
      p = 2 ∨ p = 3 ∨ p = 19 := by
    intro r hr h47' p pp hd
    obtain ⟨hrQ, _, hroot⟩ := hRmem r hr
    have hd1 : r + 1 ∣ Pn := by
      rw [hPn]
      exact Finset.dvd_prod_of_mem (fun x => x + 1) hrQ
    have hdL : p ∣ 2 ^ (m + 1) * 1186569 * Pd := by
      rw [← hbal]
      exact (hd.trans hd1).mul_left _
    rw [hPd] at hdL
    rcases OMAS7aux.prime_dvd_rhs hprime m pp hdL with e | e | e | e | hpQ
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr e)
    · rw [e] at hd
      exact absurd hd (hS r hrQ)
    · by_cases h47p : p = 47
      · rw [h47p] at hd
        exact absurd hd h47'
      · exact absurd hd (hroot p (Finset.mem_erase.mpr ⟨h47p, hpQ⟩))
  -- budgets
  have hb3 : ∑ r ∈ R, (r + 1).factorization 3 ≤ 4 := by
    have hd3 : 3 ^ (∑ r ∈ R, (r + 1).factorization 3) ∣ ∏ r ∈ R, (r + 1) := by
      rw [← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_dvd_prod_of_dvd _ _ (fun r _ => Nat.ordProj_dvd (r + 1) 3)
    have e48 : ∏ r ∈ insert 47 R, (r + 1) = 48 * ∏ r ∈ R, (r + 1) := by
      rw [Finset.prod_insert h47R]
    have hsub : insert 47 R ⊆ Q := Finset.insert_subset h47 (hRsub.trans hsubQ)
    have h1 : 3 ^ (∑ r ∈ R, (r + 1).factorization 3 + 1) ∣ Pn := by
      have h2 : 3 * 3 ^ (∑ r ∈ R, (r + 1).factorization 3) ∣ 48 * ∏ r ∈ R, (r + 1) :=
        mul_dvd_mul (by norm_num) hd3
      rw [← e48] at h2
      rw [hPn, pow_succ']
      exact h2.trans (Finset.prod_dvd_prod_of_subset _ _ _ hsub)
    have h2 : 3 ^ (∑ r ∈ R, (r + 1).factorization 3 + 1) ∣
        3 ^ 5 * (2 ^ (m + 1) * 4883 * Pd) := by
      have : 3 ^ 5 * (2 ^ (m + 1) * 4883 * Pd) = 2 ^ (m + 1) * 1186569 * Pd := by ring
      rw [this, ← hbal]
      exact h1.trans (dvd_mul_left Pn _)
    have hnd : ¬ 3 ∣ 2 ^ (m + 1) * 4883 * Pd := by
      rw [hPd]
      exact OMAS7aux.not_dvd_prod hprime m Nat.prime_three (by norm_num) h3Q (by norm_num)
    have := OMAS7aux.exp_le Nat.prime_three hnd h2
    omega
  have hb19 : ∑ r ∈ R, (r + 1).factorization 19 ≤ 1 := by
    have hd3 : 19 ^ (∑ r ∈ R, (r + 1).factorization 19) ∣ ∏ r ∈ R, (r + 1) := by
      rw [← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_dvd_prod_of_dvd _ _ (fun r _ => Nat.ordProj_dvd (r + 1) 19)
    have h1 : 19 ^ (∑ r ∈ R, (r + 1).factorization 19) ∣ Pn := by
      rw [hPn]
      exact hd3.trans (Finset.prod_dvd_prod_of_subset _ _ _ (hRsub.trans hsubQ))
    have h2 : 19 ^ (∑ r ∈ R, (r + 1).factorization 19) ∣
        19 ^ 1 * (2 ^ (m + 1) * 62451 * Pd) := by
      have : 19 ^ 1 * (2 ^ (m + 1) * 62451 * Pd) = 2 ^ (m + 1) * 1186569 * Pd := by ring
      rw [this, ← hbal]
      exact h1.trans (dvd_mul_left Pn _)
    have hnd : ¬ 19 ∣ 2 ^ (m + 1) * 62451 * Pd := by
      rw [hPd]
      exact OMAS7aux.not_dvd_prod hprime m (by norm_num) (by norm_num) h19Q (by norm_num)
    exact OMAS7aux.exp_le (by norm_num) hnd h2
  -- numerical objects
  obtain ⟨ww, hww⟩ : ∃ ww : ℕ → ℕ, ∀ r, ww r =
      (r + 1).factorization 3 + (r + 1).factorization 19 := ⟨_, fun _ => rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : ℕ → ℚ, ∀ r, x r = 2 / ((r : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have hWsum : ∑ r ∈ R, ww r ≤ 5 := by
    have : ∑ r ∈ R, ww r =
        ∑ r ∈ R, (r + 1).factorization 3 + ∑ r ∈ R, (r + 1).factorization 19 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun r _ => hww r)
    omega
  have hR47 : (R.filter (fun r => 47 ∣ r + 1)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    rw [Finset.mem_filter] at ha hb
    exact hU 47 h47 a (hRmem a ha.1).1 b (hRmem b hb.1).1 ha.2 hb.2
  have hR127 : (R.filter (fun r => r = 127)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    rw [Finset.mem_filter] at ha hb
    rw [ha.2, hb.2]
  have hge48 : ∀ r ∈ R, 48 ≤ r := by
    intro r hr
    have := hge r (hRmem r hr).1
    have := (hRmem r hr).2.1
    omega
  have hfac : ∀ r ∈ R, ¬ 47 ∣ r + 1 →
      r + 1 = 2 ^ (r + 1).factorization 2 * 3 ^ (r + 1).factorization 3 *
        19 ^ (r + 1).factorization 19 :=
    fun r hr h47' => OMAS7aux.fac3 (Nat.succ_ne_zero r) (hsupp r hr h47')
  -- 47 dividing r+1 forces r large
  have hbig : ∀ r ∈ R, 47 ∣ r + 1 → 281 ≤ r := by
    intro r hr hd
    have hp := hprime r (hRmem r hr).1
    have h48 := hge48 r hr
    have dv : ∀ p : ℕ, p.Prime → p < r → ¬ p ∣ r := fun p pp hlt h => by
      have := (Nat.prime_dvd_prime_iff_eq pp hp).mp h
      omega
    have d2 := dv 2 (by norm_num) (by omega)
    have d3 := dv 3 (by norm_num) (by omega)
    have d11 := dv 11 (by norm_num) (by omega)
    obtain ⟨k, hk⟩ := hd
    by_contra hlt
    have hk5 : k ≤ 5 := by omega
    interval_cases k <;> omega
  obtain ⟨z, hz⟩ : ∃ z : ℕ → ℚ, ∀ r, z r =
      if (¬ 47 ∣ r + 1 ∧ ww r = 0 ∧ r ≠ 127) then x r else 0 := ⟨_, fun _ => rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : ℕ → ℚ, ∀ r, y r = (ww r : ℚ) / 70 +
      (if 47 ∣ r + 1 then (1 : ℚ) else 0) / 140 + (if r = 127 then (1 : ℚ) else 0) / 63 + z r :=
    ⟨_, fun _ => rfl⟩
  have hxy : ∀ r ∈ R, x r ≤ y r := by
    intro r hr
    obtain ⟨hrQ, hr47, _⟩ := hRmem r hr
    have hp := hprime r hrQ
    have h48 := hge48 r hr
    have hr1 : (48 : ℚ) ≤ r := by exact_mod_cast h48
    have hz0 : 0 ≤ z r := by
      rw [hz]
      split_ifs
      · rw [hx]
        exact div_nonneg (by norm_num) (by linarith)
      · exact le_refl _
    have hA0 : (0 : ℚ) ≤ (if 47 ∣ r + 1 then (1 : ℚ) else 0) / 140 := by
      split_ifs <;> norm_num
    have hE0 : (0 : ℚ) ≤ (if r = 127 then (1 : ℚ) else 0) / 63 := by
      split_ifs <;> norm_num
    have hw0 : (0 : ℚ) ≤ (ww r : ℚ) / 70 := by positivity
    rw [hy]
    by_cases h127 : r = 127
    · have hx127 : x r = 1 / 63 := by
        rw [hx, h127]
        norm_num
      have : (if r = 127 then (1 : ℚ) else 0) / 63 = 1 / 63 := by rw [if_pos h127]
      linarith
    · by_cases h47d : 47 ∣ r + 1
      · have h281 := hbig r hr h47d
        have hr281 : (281 : ℚ) ≤ r := by exact_mod_cast h281
        have : (if 47 ∣ r + 1 then (1 : ℚ) else 0) / 140 = 1 / 140 := by rw [if_pos h47d]
        have hx140 : x r ≤ 1 / 140 := by
          rw [hx, div_le_div_iff₀ (by linarith) (by norm_num)]
          linarith
        linarith
      · have hf := hfac r hr h47d
        rcases OMAS7aux.pt hp h48 h127 hf with hlt | ⟨hw, ha⟩
        · have hlt' : (140 : ℚ) ≤ (ww r : ℚ) * ((r : ℚ) - 1) := by
            have h0 : 140 ≤ ww r * (r - 1) := by
              rw [hww]
              exact hlt
            have h1 : ((140 : ℕ) : ℚ) ≤ (((ww r) * (r - 1) : ℕ) : ℚ) := by
              exact_mod_cast h0
            rw [Nat.cast_mul, Nat.cast_sub (by omega)] at h1
            simpa using h1
          have hx70 : x r ≤ (ww r : ℚ) / 70 := by
            rw [hx, div_le_div_iff₀ (by linarith) (by norm_num)]
            linarith
          linarith
        · have hw' : ww r = 0 := by
            rw [hww]
            exact hw
          have hzr : z r = x r := by
            rw [hz, if_pos ⟨h47d, hw', h127⟩]
          linarith
  -- the Mersenne tail
  have hZ : ∑ r ∈ R, z r ≤ 1 / 1024 := by
    obtain ⟨S, hSdef⟩ : ∃ S : Finset ℕ,
        S = R.filter (fun r => ¬ 47 ∣ r + 1 ∧ ww r = 0 ∧ r ≠ 127) := ⟨_, rfl⟩
    have e : ∑ r ∈ R, z r = ∑ r ∈ S, x r := by
      rw [hSdef, Finset.sum_filter]
      exact Finset.sum_congr rfl (fun r _ => hz r)
    rw [e]
    obtain ⟨a2, ha2⟩ : ∃ a2 : ℕ → ℕ, ∀ r, a2 r = (r + 1).factorization 2 :=
      ⟨_, fun _ => rfl⟩
    have hS' : ∀ r ∈ S, r + 1 = 2 ^ a2 r ∧ 13 ≤ a2 r := by
      intro r hr
      rw [hSdef, Finset.mem_filter] at hr
      obtain ⟨hrR, h47d, hw, h127⟩ := hr
      have hf := hfac r hrR h47d
      have hw' : (r + 1).factorization 3 = 0 ∧ (r + 1).factorization 19 = 0 := by
        rw [hww] at hw
        omega
      have hp := hprime r (hRmem r hrR).1
      have h48 := hge48 r hrR
      rcases OMAS7aux.pt hp h48 h127 hf with h | ⟨_, h13⟩
      · rw [hw'.1, hw'.2] at h
        simp at h
      · rw [hw'.1, hw'.2] at hf
        refine ⟨?_, ?_⟩
        · rw [ha2]
          simpa using hf
        · rw [ha2]
          exact h13
    have hle : ∀ r ∈ S, x r ≤ 1 / (2 : ℚ) ^ (a2 r - 2) := by
      intro r hr
      obtain ⟨hr1, h13⟩ := hS' r hr
      have hrR : r ∈ R := by
        rw [hSdef, Finset.mem_filter] at hr
        exact hr.1
      have h48 : (48 : ℚ) ≤ r := by exact_mod_cast hge48 r hrR
      have hc : (r : ℚ) + 1 = 2 ^ a2 r := by exact_mod_cast hr1
      have hu4 : (2 : ℚ) ^ a2 r = 2 ^ (a2 r - 2) * 4 := by
        rw [show (4 : ℚ) = 2 ^ 2 by norm_num, ← pow_add]
        congr 1
        omega
      have hu : (1 : ℚ) ≤ 2 ^ (a2 r - 2) := one_le_pow₀ (by norm_num)
      rw [hx, div_le_div_iff₀ (by linarith) (by positivity)]
      linarith
    have hinjS : Set.InjOn a2 (S : Set ℕ) := by
      intro r1 h1 r2 h2 he
      have g1 := (hS' r1 h1).1
      have g2 := (hS' r2 h2).1
      rw [he] at g1
      omega
    calc ∑ r ∈ S, x r ≤ ∑ r ∈ S, 1 / (2 : ℚ) ^ (a2 r - 2) := Finset.sum_le_sum hle
      _ = ∑ a ∈ S.image a2, 1 / (2 : ℚ) ^ (a - 2) := (Finset.sum_image (f := fun a : ℕ => 1 / (2 : ℚ) ^ (a - 2)) hinjS).symm
      _ ≤ 1 / 1024 := by
        apply OMAS7aux.tail2
        intro a ha
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp ha
        exact (hS' r hr).2
  have hsum : ∑ r ∈ R, x r ≤ 5 / 70 + 1 / 140 + 1 / 63 + 1 / 1024 := by
    have h1 : ∑ r ∈ R, x r ≤ ∑ r ∈ R, y r := Finset.sum_le_sum hxy
    have h2 : ∑ r ∈ R, y r = (∑ r ∈ R, (ww r : ℚ)) / 70 +
        (∑ r ∈ R, (if 47 ∣ r + 1 then (1 : ℚ) else 0)) / 140 +
        (∑ r ∈ R, (if r = 127 then (1 : ℚ) else 0)) / 63 + ∑ r ∈ R, z r := by
      simp only [hy, Finset.sum_add_distrib, ← Finset.sum_div]
    have h3 : (∑ r ∈ R, (if 47 ∣ r + 1 then (1 : ℚ) else 0)) ≤ 1 := by
      rw [Finset.sum_boole]
      exact_mod_cast hR47
    have h4 : (∑ r ∈ R, (if r = 127 then (1 : ℚ) else 0)) ≤ 1 := by
      rw [Finset.sum_boole]
      exact_mod_cast hR127
    have h5 : (∑ r ∈ R, (ww r : ℚ)) ≤ 5 := by
      have : ((∑ r ∈ R, ww r : ℕ) : ℚ) ≤ 5 := by exact_mod_cast hWsum
      simpa using this
    linarith
  have hxnn : ∀ r ∈ R, 0 ≤ x r := by
    intro r hr
    have h48 : (48 : ℚ) ≤ r := by exact_mod_cast hge48 r hr
    rw [hx]
    exact div_nonneg (by norm_num) (by linarith)
  obtain ⟨hpr1, hpr2⟩ := OMAS7aux.prod_one_add_le x R hxnn (by linarith)
  have hh : ∏ r ∈ R, (((r : ℚ) + 1) / ((r : ℚ) - 1)) = ∏ r ∈ R, (1 + x r) := by
    refine Finset.prod_congr rfl (fun r hr => ?_)
    have h48 : (48 : ℚ) ≤ r := by exact_mod_cast hge48 r hr
    have hne : (r : ℚ) - 1 ≠ 0 := by
      intro h
      linarith
    rw [hx, one_add_div hne]
    congr 1
    ring
  rw [hh] at htel
  have hP0 : 0 ≤ ∏ r ∈ R, (1 + x r) := le_trans zero_le_one hpr2
  have hP1 : (∏ r ∈ R, (1 + x r)) * (1 - (5 / 70 + 1 / 140 + 1 / 63 + 1 / 1024)) ≤ 1 :=
    calc (∏ r ∈ R, (1 + x r)) * (1 - (5 / 70 + 1 / 140 + 1 / 63 + 1 / 1024))
        ≤ (∏ r ∈ R, (1 + x r)) * (1 - ∑ r ∈ R, x r) :=
          mul_le_mul_of_nonneg_left (by linarith) hP0
      _ ≤ 1 := hpr1
  obtain ⟨G, hG⟩ : ∃ G : ℚ, G = ∏ q ∈ Q, (((q : ℚ) + 1) / q) := ⟨_, rfl⟩
  rw [← hG] at htel
  have hG1 : G * (1 - (5 / 70 + 1 / 140 + 1 / 63 + 1 / 1024)) ≤ 48 / 47 := by
    calc G * (1 - (5 / 70 + 1 / 140 + 1 / 63 + 1 / 1024))
        ≤ (48 / 47 * ∏ r ∈ R, (1 + x r)) * (1 - (5 / 70 + 1 / 140 + 1 / 63 + 1 / 1024)) :=
          mul_le_mul_of_nonneg_right htel (by norm_num)
      _ = 48 / 47 * ((∏ r ∈ R, (1 + x r)) * (1 - (5 / 70 + 1 / 140 + 1 / 63 + 1 / 1024))) := by
          ring
      _ ≤ 48 / 47 * 1 := mul_le_mul_of_nonneg_left hP1 (by norm_num)
      _ = 48 / 47 := by norm_num
  have hGle : G ≤ 11291 / 10000 := by linarith
  -- the balance in the rationals
  have hPdpos : (0 : ℚ) < Pd := by
    apply Nat.cast_pos.mpr
    rw [hPd]
    exact Finset.prod_pos (fun q hq => (hprime q hq).pos)
  have hGdiv : G = (Pn : ℚ) / (Pd : ℚ) := by
    rw [hG, Finset.prod_div_distrib, hPn, hPd]
    push_cast
    try rfl
  have hGP : G * Pd = Pn := by
    rw [hGdiv]
    field_simp
  have hbalQ : ((2 : ℚ) ^ m + 1) * 2097152 * Pn = 2 ^ (m + 1) * 1186569 * Pd := by
    exact_mod_cast hbal
  rw [pow_succ] at hbalQ
  have ht : (1000 : ℚ) ≤ 2 ^ m := by
    have h1 : (2 : ℕ) ^ 128 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
    have h2 : (1000 : ℕ) ≤ 2 ^ m := le_trans (by norm_num) h1
    exact_mod_cast h2
  have h0 : Pd * (((2 ^ m + 1) * 2097152) * G - 2 * 2 ^ m * 1186569) = 0 := by
    linear_combination ((2 ^ m + 1) * 2097152 : ℚ) * hGP + hbalQ
  have hE : ((2 ^ m + 1) * 2097152) * G = 2 * 2 ^ m * 1186569 := by
    rcases mul_eq_zero.mp h0 with h | h
    · exact absurd h (ne_of_gt hPdpos)
    · linarith
  have hmul := mul_le_mul_of_nonneg_left hGle (by positivity : (0 : ℚ) ≤ (2 ^ m + 1) * 2097152)
  linarith
