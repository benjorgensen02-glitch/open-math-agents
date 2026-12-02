import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R2_H3_R2_H1_R2
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R3.H1.R3.H1.R2.H3.R2.H1.R2.H1
-- Write C(x,f) for the number of prime factors of x (with multiplicity) satisfying f.
-- C is additive on products of nonzero numbers, C(2^j,f) = 0 when f 2 is false, and
-- C(r,f) is 1 or 0 for a prime r. Applying C to the balance, once with w and once with
-- membership in Q, and using that each p in P with w p has a prime q of Q dividing p+1,
-- gives the bound.

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R2_H3_R2_H1_R2.H1 := by
  classical
  intro A j d P Q hA hd hP hQ w hw2 hW hbal
  have cadd : ∀ (f : ℕ → Bool) {x y : ℕ}, x ≠ 0 → y ≠ 0 →
      (x * y).primeFactorsList.countP f
        = x.primeFactorsList.countP f + y.primeFactorsList.countP f := by
    intro f x y hx hy
    rw [(Nat.perm_primeFactorsList_mul hx hy).countP_eq f, List.countP_append]
  have cprod : ∀ (S : Finset ℕ) (f : ℕ → Bool) (g : ℕ → ℕ), (∀ p ∈ S, g p ≠ 0) →
      (∏ p ∈ S, g p).primeFactorsList.countP f
        = ∑ p ∈ S, (g p).primeFactorsList.countP f := by
    intro S
    refine Finset.induction_on S ?_ ?_
    · intro f g _
      simp
    · intro a S ha ih f g hg
      have hS : ∀ p ∈ S, g p ≠ 0 := fun p hp => hg p (Finset.mem_insert_of_mem hp)
      rw [Finset.prod_insert ha, Finset.sum_insert ha,
        cadd f (hg a (Finset.mem_insert_self a S)) (Finset.prod_ne_zero_iff.mpr hS),
        ih f g hS]
  have cprime : ∀ (f : ℕ → Bool) (r : ℕ), r.Prime →
      r.primeFactorsList.countP f = if f r = true then 1 else 0 := by
    intro f r hr
    rw [Nat.primeFactorsList_prime hr]
    by_cases h : f r = true <;> simp [h]
  have c2 : ∀ (f : ℕ → Bool), f 2 = false → ∀ k : ℕ,
      (2 ^ k).primeFactorsList.countP f = 0 := by
    intro f hf k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, cadd f (pow_ne_zero k (by norm_num)) (by norm_num), ih,
        cprime f 2 Nat.prime_two]
      simp [hf]
  have hP0 : ∀ p ∈ P, p ≠ 0 := fun p hp => (hP p hp).ne_zero
  have key : ∀ (f : ℕ → Bool), f 2 = false →
      A.primeFactorsList.countP f + ∑ p ∈ P, (p + 1).primeFactorsList.countP f
        = d.primeFactorsList.countP f + ∑ p ∈ P, p.primeFactorsList.countP f := by
    intro f hf
    have h : (A * ∏ p ∈ P, (p + 1)).primeFactorsList.countP f
        = ((2 ^ j * d) * ∏ p ∈ P, p).primeFactorsList.countP f := by rw [hbal]
    have e1 := cprod P f (fun p => p + 1) (fun p _ => Nat.succ_ne_zero p)
    have e2 := cprod P f (fun p => p) hP0
    have hpd : 2 ^ j * d ≠ 0 := mul_ne_zero (pow_ne_zero j (by norm_num)) hd.ne'
    rw [cadd f hA.ne' (Finset.prod_ne_zero_iff.mpr (fun p _ => Nat.succ_ne_zero p)),
      cadd f hpd (Finset.prod_ne_zero_iff.mpr hP0),
      cadd f (pow_ne_zero j (by norm_num)) hd.ne', c2 f hf j, e1, e2] at h
    omega
  have sumprime : ∀ (f : ℕ → Bool), ∑ p ∈ P, p.primeFactorsList.countP f
      = (P.filter (fun p => f p = true)).card := by
    intro f
    rw [Finset.card_filter]
    exact Finset.sum_congr rfl (fun p hp => cprime f p (hP p hp))
  -- first count: w
  have k1 := key w hw2
  rw [sumprime w] at k1
  -- second count: membership in Q
  have hQ2 : (fun x => decide (x ∈ Q)) 2 = false := by
    simp only [decide_eq_false_iff_not]
    intro h
    exact (hQ 2 h).2 rfl
  have k2 := key (fun x => decide (x ∈ Q)) hQ2
  rw [sumprime (fun x => decide (x ∈ Q))] at k2
  have hsub : P.filter (fun p => decide (p ∈ Q) = true) ⊆ Q := by
    intro p hp
    have := (Finset.mem_filter.mp hp).2
    simpa using this
  have hcardQ := Finset.card_le_card hsub
  -- each p with w p has a prime of Q dividing p+1
  have hone : (P.filter (fun p => w p = true)).card
      ≤ ∑ p ∈ P.filter (fun p => w p = true),
          (p + 1).primeFactorsList.countP (fun q => decide (q ∈ Q)) := by
    rw [Finset.card_eq_sum_ones]
    apply Finset.sum_le_sum
    intro p hp
    obtain ⟨hpP, hwp⟩ := Finset.mem_filter.mp hp
    obtain ⟨q, hqQ, hqd⟩ := hW p hpP hwp
    have hmem : q ∈ (p + 1).primeFactorsList :=
      (Nat.mem_primeFactorsList (Nat.succ_ne_zero p)).mpr ⟨(hQ q hqQ).1, hqd⟩
    exact List.countP_pos_iff.mpr ⟨q, hmem, by simpa using hqQ⟩
  have hsum : ∑ p ∈ P.filter (fun p => w p = true),
        (p + 1).primeFactorsList.countP (fun q => decide (q ∈ Q))
      ≤ ∑ p ∈ P, (p + 1).primeFactorsList.countP (fun q => decide (q ∈ Q)) :=
    Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  omega
