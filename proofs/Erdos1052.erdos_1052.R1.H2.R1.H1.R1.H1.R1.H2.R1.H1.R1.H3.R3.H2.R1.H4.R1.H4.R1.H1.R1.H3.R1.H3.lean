import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R3.H2.R1.H4.R1.H4.R1.H1.R1.H3.R1.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R3.H2.R1.H4.R1.H4.R1.H1.R1.H3.R1
-- Credit: @benjorgensen02-glitch
-- The argument (a finite search over the successor forest, bounded by a leaf product) was prompted by a partial
-- answer from Gemini, which proposed this case tree; the search was designed and checked in Lean here.
-- Every prime above 191 in R has an odd successor part built from 47, 61, 73, 191, at most three factors of three
-- and smaller members of R, each used once. The abundancy product must lie just below a fixed rational number.
-- A product bound over the minimal members of the forest closes every branch before 2^67. The search is cut into
-- small kernel checks. A base three Fermat test and a gcd test discard composite candidates.


namespace OMA.P04
open Finset

/-! Search functions -/

structure Cand where
  q : ℕ
  l : List ℕ
  e : ℕ

structure St where
  P : ℕ
  Q : ℕ
  free : List ℕ
  new : List ℕ
  s3 : ℕ

def primorial : ℕ := 7799922041683461553249199106329813876687996789903550945093032474868511536164700810

def adm (q : ℕ) : Bool :=
  (q+1)%5 != 0 && (q+1)%19 != 0 && (q+1)%257 != 0 && (q+1)%9 != 0 &&
    q != 257 && q != 331 && q != 661

def pm (m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | f+1, e => bif Nat.beq e 0 then 1 else
      Nat.mod (Nat.mul (Nat.pow (pm m f (Nat.div e 256)) 256) (Nat.pow 3 (Nat.mod e 256))) m

def coarse (q g : ℕ) : Bool := Nat.blt 1 g && Nat.blt g q

def pass (j q : ℕ) : Bool :=
  adm q && !(coarse q (Nat.gcd q primorial)) && Nat.beq (pm q (j/8+2) (q-1)) 1

def up (B : ℕ) : ℕ → ℕ → ℕ
  | 0, v => v
  | f+1, v => bif Nat.blt B v then v else up B f (2*v)

def prods (B : ℕ) : List ℕ → List (ℕ × List ℕ)
  | [] => [(1, [])]
  | r :: rs =>
    let t := prods B rs
    t ++ (t.filter (fun x => Nat.ble (r*x.1) B)).map (fun x => (r*x.1, r :: x.2))

def insertC (c : Cand) : List Cand → List Cand
  | [] => [c]
  | d :: ds => bif Nat.ble c.q d.q then c :: d :: ds else d :: insertC c ds

def gen (j : ℕ) (x : ℕ × List ℕ) (e : ℕ) (acc : List Cand) : List Cand :=
  let mm := x.1 * 3^e
  bif Nat.ble mm (2^j) then
    let q := up (2^j) (j+2) (2*mm) - 1
    bif Nat.blt 191 q && Nat.blt (2^j) q && Nat.ble q (2^(j+1)) && pass j q then
      insertC ⟨q, x.2, e⟩ acc
    else acc
  else acc

def cands (j : ℕ) (st : St) : List Cand :=
  (prods (2^j) st.free).foldr
    (fun x acc => gen j x 0 (bif st.s3 == 0 then acc else gen j x 1 acc)) []

def wmin (p : Cand → Bool) : ℕ → List Cand → ℕ
  | m, [] => m
  | m, c :: cs => wmin p (bif p c && Nat.blt c.q m then c.q else m) cs

def mers (h : ℕ) : List ℕ := [8191, 131071, 524287, 2147483647].filter (fun x => Nat.blt h x)

def bounds (j : ℕ) (C : List Cand) (st : St) : List ℕ :=
  let h := 2^(j+1)
  st.free.map (fun r => max (wmin (fun c => c.l.contains r) (h+1) C) (2*r-1)) ++
  st.new.map (fun r => max (h+1) (2*r-1)) ++
  List.replicate st.s3 (wmin (fun c => c.e == 1) (h+1) C) ++
  (C.filter (fun c => c.l.isEmpty && c.e == 0)).map Cand.q ++
  mers h

def mulUp : List ℕ → ℕ
  | [] => 1
  | b :: bs => (b+1) * mulUp bs

def mulDown : List ℕ → ℕ
  | [] => 1
  | b :: bs => (b-1) * mulDown bs

section
variable (TN TD LN LD : ℕ)

def low (st : St) : Bool := Nat.ble (TN * st.Q) (st.P * TD)

def high (j : ℕ) (C : List Cand) (st : St) : Bool :=
  let bs := bounds j C st
  Nat.ble (st.P * (mulUp bs * (2^58+1)) * LD) (LN * st.Q * (mulDown bs * 2^58))

def compat (c : Cand) (s : ℕ) (d : Cand) : Bool :=
  d.l.all (fun x => !(c.l.contains x)) && Nat.ble d.e s

def incl (st : St) (c : Cand) : St :=
  ⟨st.P * (c.q+1), st.Q * c.q, st.free.filter (fun x => !(c.l.contains x)), c.q :: st.new,
    st.s3 - c.e⟩

def node (next : St → Bool) (j : ℕ) : ℕ → List Cand → St → Bool
  | 0, _, _ => false
  | f+1, C, st =>
    bif low TN TD st then true
    else bif high LN LD j C st then true
    else match C with
      | [] => next ⟨st.P, st.Q, st.free ++ st.new, [], st.s3⟩
      | c :: cs =>
        bif node next j f cs st then
          node next j f (cs.filter (compat c (st.s3 - c.e))) (incl st c)
        else false

def go : ℕ → ℕ → St → Bool
  | 0, _, _ => false
  | n+1, j, st =>
    let C := cands j st
    node TN TD LN LD (go n (j+1)) j (C.length+1) C st

end

/-! The target ratio -/

def tn : ℕ := 2*(3^5*257*37*31*47)*(61*73*191)
def td : ℕ := 2^27*48*(62*74*192)
def ln : ℕ := tn*(2^262-1)
def ld : ℕ := td*2^262

def root : St := ⟨1, 1, [47,61,73,191], [], 3⟩

end OMA.P04

namespace OMA.P04
open Finset

/-! Product bounds -/

def w (x : ℕ) : ℚ := ((x:ℚ)+1)/((x:ℚ)-1)

lemma one_le_w {x : ℕ} (h : 2 ≤ x) : 1 ≤ w x := by
  have h' : (2:ℚ) ≤ x := by exact_mod_cast h
  unfold w
  rw [le_div_iff₀ (by linarith)]
  linarith

lemma w_anti {x y : ℕ} (h : 2 ≤ x) (hxy : x ≤ y) : w y ≤ w x := by
  have h' : (2:ℚ) ≤ x := by exact_mod_cast h
  have hy : (x:ℚ) ≤ y := by exact_mod_cast hxy
  unfold w
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- Each finite family closed under successors is bounded by its minimal members. -/
lemma frontier (A : ℕ → Finset ℕ) (U : Finset ℕ)
    (big : ∀ u ∈ U, 2 ≤ u)
    (child : ∀ u ∈ U, ∀ s ∈ A u, 2 ≤ s ∧ 2*s ≤ u+1)
    (disj : ∀ u ∈ U, ∀ v ∈ U, u ≠ v → Disjoint (A u) (A v)) :
    (∏ u ∈ U, (((u:ℚ)+1)/u)) ≤ ∏ u ∈ U.filter (fun u => Disjoint (A u) U), w u := by
  classical
  have key : ∀ V : Finset ℕ, V ⊆ U →
      (∏ u ∈ V, (((u:ℚ)+1)/u)) *
        (∏ t ∈ V.filter (fun t => ∀ v ∈ V, t ∉ A v), ((t:ℚ)/((t:ℚ)-1)))
        ≤ ∏ u ∈ V.filter (fun u => Disjoint (A u) V), w u := by
    intro V
    induction V using Finset.induction_on_max with
    | empty => intro _; simp
    | insert p V lt ih =>
      intro sub
      have pU : p ∈ U := sub (mem_insert_self ..)
      have subV : V ⊆ U := fun x hx => sub (mem_insert_of_mem hx)
      have pV : p ∉ V := fun h => lt_irrefl p (lt p h)
      have ih' := ih subV
      have p2 := big p pU
      have pq : (2:ℚ) ≤ p := by exact_mod_cast p2
      have notA : ∀ v ∈ insert p V, p ∉ A v := by
        intro v hv bad
        have vU := sub hv
        have hc := child v vU p bad
        rcases mem_insert.mp hv with rfl | hv'
        · omega
        · have := lt v hv'; omega
      set C := V.filter (fun t => t ∈ A p) with hC
      set R := V.filter (fun t => ∀ v ∈ V, t ∉ A v) with hR
      have CR : C ⊆ R := by
        intro t ht
        obtain ⟨tV, tA⟩ := mem_filter.mp ht
        refine mem_filter.mpr ⟨tV, fun v hv bad => ?_⟩
        have ne : p ≠ v := fun h => pV (h ▸ hv)
        exact Finset.disjoint_left.mp (disj p pU v (subV hv) ne) tA bad
      have roots : (insert p V).filter (fun t => ∀ v ∈ insert p V, t ∉ A v)
          = insert p (R \ C) := by
        ext t
        simp only [mem_filter, mem_insert, mem_sdiff, hR, hC]
        constructor
        · rintro ⟨rfl | tV, h⟩
          · exact Or.inl rfl
          · refine Or.inr ⟨⟨tV, fun v hv => h v (Or.inr hv)⟩, ?_⟩
            rintro ⟨_, bad⟩
            exact h p (Or.inl rfl) bad
        · rintro (h | ⟨⟨tV, h⟩, hc⟩)
          · subst h
            exact ⟨Or.inl rfl, fun v hv => notA v (mem_insert.mpr hv)⟩
          · refine ⟨Or.inr tV, fun v hv => ?_⟩
            rcases hv with rfl | hv
            · exact fun bad => hc ⟨tV, bad⟩
            · exact h v hv
      have pR : p ∉ R \ C := fun h => pV (mem_filter.mp (mem_sdiff.mp h).1).1
      have front : (insert p V).filter (fun u => Disjoint (A u) (insert p V))
          = (if C = ∅ then insert p (V.filter (fun u => Disjoint (A u) V))
             else V.filter (fun u => Disjoint (A u) V)) := by
        have same : ∀ u ∈ V, (Disjoint (A u) (insert p V) ↔ Disjoint (A u) V) := by
          intro u hu
          rw [Finset.disjoint_insert_right]
          exact and_iff_right (notA u (mem_insert_of_mem hu))
        have atp : Disjoint (A p) (insert p V) ↔ C = ∅ := by
          rw [Finset.disjoint_insert_right, and_iff_right (notA p (mem_insert_self ..))]
          rw [hC, Finset.filter_eq_empty_iff, Finset.disjoint_right]
        rw [Finset.filter_insert, Finset.filter_congr same]
        by_cases h : C = ∅
        · rw [if_pos (atp.mpr h), if_pos h]
        · rw [if_neg (mt atp.mp h), if_neg h]
      have posf : ∀ t ∈ V, (1:ℚ) ≤ (t:ℚ)/((t:ℚ)-1) := by
        intro t ht
        have : (2:ℚ) ≤ t := by exact_mod_cast big t (subV ht)
        rw [le_div_iff₀ (by linarith)]; linarith
      set X := ∏ u ∈ V, (((u:ℚ)+1)/u) with hX
      set Y := ∏ t ∈ R \ C, ((t:ℚ)/((t:ℚ)-1)) with hY
      set Z := ∏ t ∈ C, ((t:ℚ)/((t:ℚ)-1)) with hZ
      have split : ∏ t ∈ R, ((t:ℚ)/((t:ℚ)-1)) = Y * Z := (Finset.prod_sdiff CR).symm
      have X0 : 0 ≤ X := Finset.prod_nonneg (fun u _ => by positivity)
      have Y0 : 0 ≤ Y := Finset.prod_nonneg (fun t ht =>
        le_trans zero_le_one (posf t (mem_filter.mp (mem_sdiff.mp ht).1).1))
      have wp : (((p:ℚ)+1)/p) * ((p:ℚ)/((p:ℚ)-1)) = w p := by
        unfold w
        have a : (p:ℚ) ≠ 0 := by linarith
        have b : (p:ℚ)-1 ≠ 0 := by linarith
        field_simp
      rw [prod_insert pV, roots, prod_insert pR, front, ← hX, ← hY]
      have lhs : (((p:ℚ)+1)/p) * X * (((p:ℚ)/((p:ℚ)-1)) * Y) = w p * (X * Y) := by
        rw [← wp]; ring
      rw [lhs]
      rw [split] at ih'
      have w0 : 0 ≤ w p := le_trans zero_le_one (one_le_w p2)
      by_cases h : C = ∅
      · have Z1 : Z = 1 := by rw [hZ, h, prod_empty]
        have pF : p ∉ V.filter (fun u => Disjoint (A u) V) := fun m => pV (mem_filter.mp m).1
        rw [if_pos h, prod_insert pF]
        rw [Z1, mul_one] at ih'
        exact mul_le_mul_of_nonneg_left ih' w0
      · rw [if_neg h]
        obtain ⟨t0, ht0⟩ := Finset.nonempty_iff_ne_empty.mpr h
        have t0V := (mem_filter.mp ht0).1
        have t0A := (mem_filter.mp ht0).2
        have hc := child p pU t0 t0A
        have t02 : (2:ℚ) ≤ t0 := by exact_mod_cast hc.1
        have wZ : w p ≤ Z := by
          have h1 : w p ≤ w (2*t0-1) := w_anti (by omega) (by omega)
          have h2 : w (2*t0-1) = (t0:ℚ)/((t0:ℚ)-1) := by
            unfold w
            have c : ((2*t0-1 : ℕ) : ℚ) = 2*(t0:ℚ)-1 := by
              rw [Nat.cast_sub (by omega)]; push_cast; ring
            rw [c]
            have a : (t0:ℚ)-1 ≠ 0 := by linarith
            have b : 2*(t0:ℚ)-1-1 ≠ 0 := by intro h; apply a; linarith
            rw [div_eq_div_iff b a]; ring
          have h3 : (t0:ℚ)/((t0:ℚ)-1) ≤ Z := by
            rw [hZ, ← Finset.mul_prod_erase C _ ht0]
            apply le_mul_of_one_le_right
              (le_trans zero_le_one (posf t0 t0V))
            apply Finset.one_le_prod
            intro t ht
            exact posf t (mem_filter.mp (mem_of_mem_erase ht)).1
          exact h1.trans (h2 ▸ h3)
        calc w p * (X*Y) ≤ Z * (X*Y) := mul_le_mul_of_nonneg_right wZ (mul_nonneg X0 Y0)
          _ = X * (Y*Z) := by ring
          _ ≤ _ := ih'
  have main := key U Subset.rfl
  refine le_trans ?_ main
  apply le_mul_of_one_le_right (Finset.prod_nonneg (fun u _ => by positivity))
  apply Finset.one_le_prod
  intro t ht
  have : (2:ℚ) ≤ t := by exact_mod_cast big t (mem_filter.mp ht).1
  rw [le_div_iff₀ (by linarith)]; linarith

lemma prod_w_nonneg (S : Finset ℕ) (h : ∀ u ∈ S, 2 ≤ u) : 0 ≤ ∏ u ∈ S, w u :=
  Finset.prod_nonneg (fun u hu => le_trans zero_le_one (one_le_w (h u hu)))

lemma one_le_prod_w (S : Finset ℕ) (h : ∀ u ∈ S, 2 ≤ u) : 1 ≤ ∏ u ∈ S, w u :=
  Finset.one_le_prod (fun u hu => one_le_w (h u hu))

lemma cover_union (S T V : Finset ℕ) (h : ∀ u ∈ S ∪ T, 2 ≤ u) (sub : V ⊆ S ∪ T) :
    ∏ u ∈ V, w u ≤ (∏ u ∈ S, w u) * ∏ u ∈ T, w u := by
  have hS : ∀ u ∈ S, 2 ≤ u := fun u hu => h u (mem_union_left _ hu)
  have hT : ∀ u ∈ T, 2 ≤ u := fun u hu => h u (mem_union_right _ hu)
  have a : ∏ u ∈ V, w u ≤ ∏ u ∈ S ∪ T, w u := by
    rw [← Finset.prod_sdiff sub]
    apply le_mul_of_one_le_left (prod_w_nonneg V (fun u hu => h u (sub hu)))
    exact one_le_prod_w _ (fun u hu => h u (mem_sdiff.mp hu).1)
  refine a.trans ?_
  have e : S ∪ T = S ∪ (T \ S) := by simp
  rw [e, prod_union disjoint_sdiff]
  apply mul_le_mul_of_nonneg_left _ (prod_w_nonneg S hS)
  rw [← Finset.prod_sdiff (sdiff_subset : T \ S ⊆ T)]
  apply le_mul_of_one_le_left
    (prod_w_nonneg _ (fun u hu => hT u (mem_sdiff.mp hu).1))
  exact one_le_prod_w _ (fun u hu => hT u (mem_sdiff.mp hu).1)

lemma cover_card (S : Finset ℕ) (n b : ℕ) (hb : 2 ≤ b) (hn : S.card ≤ n)
    (h : ∀ u ∈ S, b ≤ u) : ∏ u ∈ S, w u ≤ (w b)^n := by
  have a : ∏ u ∈ S, w u ≤ ∏ _u ∈ S, w b := by
    apply Finset.prod_le_prod
    · intro u hu
      exact le_trans zero_le_one (one_le_w (le_trans hb (h u hu)))
    · intro u hu; exact w_anti hb (h u hu)
  rw [prod_const] at a
  exact a.trans (pow_le_pow_right₀ (one_le_w hb) hn)

def wl (L : List ℕ) : ℚ := (L.map w).prod

lemma one_le_wl : ∀ L : List ℕ, (∀ b ∈ L, 2 ≤ b) → 1 ≤ wl L
  | [], _ => by simp [wl]
  | b :: L, h => by
    have ih := one_le_wl L (fun c hc => h c (List.mem_cons_of_mem _ hc))
    have hb := one_le_w (h b List.mem_cons_self)
    simp only [wl, List.map_cons, List.prod_cons] at ih ⊢
    exact one_le_mul_of_one_le_of_one_le hb ih

lemma wl_cons (b : ℕ) (L : List ℕ) : wl (b :: L) = w b * wl L := by simp [wl]

lemma wl_append (L M : List ℕ) : wl (L ++ M) = wl L * wl M := by simp [wl]

lemma wl_replicate (n b : ℕ) : wl (List.replicate n b) = (w b)^n := by
  simp [wl]

lemma cover_list (L : List ℕ) : ∀ S : Finset ℕ, (∀ b ∈ L, 2 ≤ b) → (∀ u ∈ S, u ∈ L) →
    ∏ u ∈ S, w u ≤ wl L := by
  induction L with
  | nil =>
    intro S _ h
    have : S = ∅ := Finset.eq_empty_of_forall_notMem (fun u hu => by simpa using h u hu)
    simp [this, wl]
  | cons b L ih =>
    intro S hL h
    have hL' : ∀ c ∈ L, 2 ≤ c := fun c hc => hL c (List.mem_cons_of_mem _ hc)
    have hb := hL b List.mem_cons_self
    have rest := ih (S.erase b) hL' (fun u hu => by
      have := h u (mem_of_mem_erase hu)
      rcases List.mem_cons.mp this with e | m
      · exact absurd e (ne_of_mem_erase hu)
      · exact m)
    rw [wl_cons]
    by_cases m : b ∈ S
    · rw [← Finset.mul_prod_erase S w m]
      exact mul_le_mul_of_nonneg_left rest (le_trans zero_le_one (one_le_w hb))
    · rw [Finset.erase_eq_of_notMem m] at rest
      exact rest.trans (le_mul_of_one_le_left
        (le_trans zero_le_one (one_le_wl L hL')) (one_le_w hb))

lemma cover_resources (A : ℕ → Finset ℕ) (bnd : ℕ → ℕ) (F : Finset ℕ) (rs : List ℕ) :
    (∀ r ∈ rs, 2 ≤ bnd r) →
    (∀ r ∈ rs, (F.filter (fun u => r ∈ A u)).card ≤ 1) →
    (∀ r ∈ rs, ∀ u ∈ F, r ∈ A u → bnd r ≤ u) →
    ∀ V : Finset ℕ, V ⊆ F → (∀ u ∈ V, 2 ≤ u) → (∀ u ∈ V, ∃ r ∈ rs, r ∈ A u) →
      ∏ u ∈ V, w u ≤ wl (rs.map bnd) := by
  induction rs with
  | nil =>
    intro _ _ _ V _ _ h
    have : V = ∅ := Finset.eq_empty_of_forall_notMem (fun u hu => by
      obtain ⟨r, hr, _⟩ := h u hu; simp at hr)
    simp [this, wl]
  | cons r rs ih =>
    intro hb hc hl V sub big h
    rw [List.map_cons, wl_cons]
    set V1 := V.filter (fun u => r ∈ A u) with hV1
    set V2 := V.filter (fun u => r ∉ A u) with hV2
    have split : ∏ u ∈ V, w u = (∏ u ∈ V1, w u) * ∏ u ∈ V2, w u :=
      (Finset.prod_filter_mul_prod_filter_not V (fun u => r ∈ A u) w).symm
    have first : ∏ u ∈ V1, w u ≤ w (bnd r) := by
      have := cover_card V1 1 (bnd r) (hb r List.mem_cons_self)
        (le_trans (card_le_card (fun u hu => by
          obtain ⟨a, b⟩ := mem_filter.mp hu
          exact mem_filter.mpr ⟨sub a, b⟩)) (hc r List.mem_cons_self))
        (fun u hu => by
          obtain ⟨a, b⟩ := mem_filter.mp hu
          exact hl r List.mem_cons_self u (sub a) b)
      simpa using this
    have second : ∏ u ∈ V2, w u ≤ wl (rs.map bnd) := by
      apply ih (fun s hs => hb s (List.mem_cons_of_mem _ hs))
        (fun s hs => hc s (List.mem_cons_of_mem _ hs))
        (fun s hs => hl s (List.mem_cons_of_mem _ hs)) V2
        (fun u hu => sub (mem_filter.mp hu).1) (fun u hu => big u (mem_filter.mp hu).1)
      intro u hu
      obtain ⟨a, b⟩ := mem_filter.mp hu
      obtain ⟨s, hs, sA⟩ := h u a
      rcases List.mem_cons.mp hs with e | m
      · exact absurd (e ▸ sA) b
      · exact ⟨s, m, sA⟩
    rw [split]
    exact mul_le_mul first second
      (prod_w_nonneg V2 (fun u hu => big u (mem_filter.mp hu).1))
      (le_trans zero_le_one (one_le_w (hb r List.mem_cons_self)))

/-- Numbers one less than large powers of two contribute very little. -/
lemma mersenne_tail (S : Finset ℕ) : ∀ n, 61 ≤ n → (∀ u ∈ S, ∃ k, n ≤ k ∧ u+1 = 2^k) →
    ∏ u ∈ S, w u ≤ 1 + 8/(2:ℚ)^n := by
  induction S using Finset.induction_on_min with
  | empty =>
    intro n _ _
    have : (0:ℚ) ≤ 8/(2:ℚ)^n := by positivity
    simp; linarith
  | insert m S lt ih =>
    intro n hn h
    have mS : m ∉ S := fun hm => lt_irrefl m (lt m hm)
    obtain ⟨k, nk, hk⟩ := h m (mem_insert_self ..)
    have rest := ih (k+1) (by omega) (fun u hu => by
      obtain ⟨j, _, hj⟩ := h u (mem_insert_of_mem hu)
      refine ⟨j, ?_, hj⟩
      have : 2^k < 2^j := by have := lt u hu; omega
      exact (Nat.pow_lt_pow_iff_right (by omega)).mp this)
    rw [prod_insert mS]
    have X8 : (8:ℚ) ≤ 2^k := by
      have : (2:ℚ)^3 ≤ 2^k := pow_le_pow_right₀ (by norm_num) (by omega)
      norm_num at this ⊢; exact this
    have mq : (m:ℚ) = 2^k - 1 := by
      have : ((m+1 : ℕ):ℚ) = ((2^k : ℕ):ℚ) := by rw [hk]
      push_cast at this; linarith
    have wm : w m = (2:ℚ)^k / (2^k - 2) := by
      unfold w; rw [mq]; congr 1 <;> ring
    have m2 : 2 ≤ m := by
      have : (2:ℚ) ≤ m := by rw [mq]; linarith
      exact_mod_cast this
    have step : w m * (1 + 8/(2:ℚ)^(k+1)) ≤ 1 + 8/(2:ℚ)^k := by
      rw [wm, pow_succ]
      set X := (2:ℚ)^k with hX
      have a : X - 2 ≠ 0 := by intro h; linarith
      have b : X ≠ 0 := by intro h; linarith
      have e1 : X / (X-2) * (1 + 8/(X*2)) = (X+4)/(X-2) := by
        field_simp; ring
      have e2 : 1 + 8/X = (X+8)/X := by field_simp
      rw [e1, e2, div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    have mono : 8/(2:ℚ)^k ≤ 8/(2:ℚ)^n :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (pow_le_pow_right₀ (by norm_num) nk)
    calc w m * ∏ u ∈ S, w u ≤ w m * (1 + 8/(2:ℚ)^(k+1)) :=
          mul_le_mul_of_nonneg_left rest (le_trans zero_le_one (one_le_w m2))
      _ ≤ 1 + 8/(2:ℚ)^k := step
      _ ≤ _ := by linarith

lemma mersenne_small : ∀ k < 61, 8 ≤ k → k ∈ ([13,17,19,31] : List ℕ) ∨
    ∃ d ∈ ([3,7,31,127,23,47,233,223,13367,431,2351,6361,179951] : List ℕ),
      d < 2^k-1 ∧ d ∣ 2^k-1 := by
  decide +kernel

/-! Soundness of the search helpers -/

lemma pm_spec (m : ℕ) : ∀ f e, e < 256^f → 1 < m → pm m f e = 3^e % m := by
  intro f
  induction f with
  | zero =>
    intro e he hm
    have : e = 0 := by simpa using he
    subst this
    simp [pm, Nat.mod_eq_of_lt hm]
  | succ f ih =>
    intro e he hm
    rw [pm]
    by_cases h0 : e = 0
    · subst h0; simp [Nat.mod_eq_of_lt hm, Nat.beq]
    have b0 : Nat.beq e 0 = false := by
      rw [Bool.eq_false_iff]; simpa [Nat.beq_eq] using h0
    have part : e/256 < 256^f := by rw [pow_succ] at he; omega
    simp only [b0, cond_false]
    have d : Nat.div e 256 = e/256 := rfl
    have r : Nat.mod e 256 = e % 256 := rfl
    rw [d, r, ih (e/256) part hm]
    show (3^(e/256) % m)^256 * 3^(e % 256) % m = 3^e % m
    rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod, ← pow_mul, ← pow_add]
    congr 2; omega

lemma pass_of_prime {j q : ℕ} (hq : q.Prime) (big : 3 < q) (a : adm q = true)
    (le : q ≤ 2^(j+1)) : pass j q = true := by
  have g : coarse q (Nat.gcd q primorial) = false := by
    unfold coarse
    rcases (Nat.dvd_prime hq).mp (Nat.gcd_dvd_left q primorial) with h | h
    · have : Nat.blt 1 (Nat.gcd q primorial) = false := by
        rw [h]; rfl
      simp [this]
    · rw [h]
      have : Nat.blt q q = false := by
        rw [Bool.eq_false_iff]; simp [Nat.blt_eq]
      simp [this]
  have f : pm q (j/8+2) (q-1) = 1 := by
    have lt : q-1 < 256^(j/8+2) := by
      have a1 : 2^(j+1) ≤ 256^(j/8+2) := by
        have : (256:ℕ) = 2^8 := by norm_num
        rw [this, ← pow_mul]
        exact Nat.pow_le_pow_right (by omega) (by omega)
      have := hq.one_lt
      omega
    rw [pm_spec q (j/8+2) (q-1) lt hq.one_lt]
    have cop : Nat.Coprime 3 q :=
      (Nat.coprime_primes Nat.prime_three hq).mpr (by omega)
    have := Nat.ModEq.pow_totient cop
    rw [Nat.totient_prime hq] at this
    rw [this, Nat.mod_eq_of_lt hq.one_lt]
  unfold pass
  rw [a, g, f]
  rfl

lemma up_spec (B : ℕ) : ∀ f v d, d ≤ f → B < v*2^d → v*2^d ≤ 2*B+1 → up B f v = v*2^d := by
  intro f
  induction f with
  | zero =>
    intro v d hd _ _
    have : d = 0 := by omega
    subst this; simp [up]
  | succ f ih =>
    intro v d hd h1 h2
    rw [up]
    by_cases h : B < v
    · have b : Nat.blt B v = true := by simpa [Nat.blt_eq] using h
      simp only [b, cond_true]
      have : d = 0 := by
        by_contra hd0
        have : 2 ≤ 2^d := by
          calc 2 = 2^1 := rfl
            _ ≤ 2^d := Nat.pow_le_pow_right (by omega) (by omega)
        have : v*2 ≤ v*2^d := Nat.mul_le_mul_left v this
        omega
      subst this; simp
    · have b : Nat.blt B v = false := by
        rw [Bool.eq_false_iff]; simpa [Nat.blt_eq] using h
      simp only [b, cond_false]
      cases d with
      | zero => simp at h1; omega
      | succ d =>
        have e : v * 2^(d+1) = 2*v*2^d := by rw [pow_succ]; ring
        rw [e] at h1 h2 ⊢
        exact ih (2*v) d (by omega) h1 h2

lemma prods_mem (B : ℕ) (hrs : List ℕ) : ∀ l : List ℕ, l.Sublist hrs → (∀ r ∈ hrs, 1 ≤ r) →
    l.prod ≤ B → (l.prod, l) ∈ prods B hrs := by
  induction hrs with
  | nil =>
    intro l h _ _
    have : l = [] := List.sublist_nil.mp h
    subst this; simp [prods]
  | cons r rs ih =>
    intro l h pos le
    have pos' : ∀ s ∈ rs, 1 ≤ s := fun s hs => pos s (List.mem_cons_of_mem _ hs)
    rw [prods]
    cases h with
    | cons _ h => exact List.mem_append_left _ (ih l h pos' le)
    | @cons_cons l' _ _ h =>
      apply List.mem_append_right
      rw [List.prod_cons] at le ⊢
      have le' : l'.prod ≤ B :=
        le_trans (Nat.le_mul_of_pos_left _ (pos r List.mem_cons_self)) le
      refine List.mem_map.mpr ⟨(l'.prod, l'), ?_, rfl⟩
      refine List.mem_filter.mpr ⟨ih l' h pos' le', ?_⟩
      simpa [Nat.ble_eq] using le

lemma mem_insertC (c d : Cand) : ∀ L, d ∈ insertC c L ↔ d = c ∨ d ∈ L
  | [] => by simp [insertC]
  | x :: xs => by
    rw [insertC]
    cases Nat.ble c.q x.q
    · simp only [cond_false, List.mem_cons, mem_insertC c d xs]
      tauto
    · simp only [cond_true, List.mem_cons]

lemma gen_keeps (j : ℕ) (x : ℕ × List ℕ) (e : ℕ) (acc : List Cand) (c : Cand) (h : c ∈ acc) :
    c ∈ gen j x e acc := by
  unfold gen
  simp only
  cases Nat.ble (x.1 * 3^e) (2^j)
  · simpa using h
  · simp only [cond_true]
    generalize (Nat.blt 191 _ && _ && _ && _) = b
    cases b
    · simpa using h
    · simp only [cond_true, mem_insertC]
      exact Or.inr h

lemma gen_adds (j : ℕ) (x : ℕ × List ℕ) (e : ℕ) (acc : List Cand) (u k : ℕ)
    (hk : 1 ≤ k) (eq : u+1 = 2^k * (x.1 * 3^e)) (lo : 2^j < u) (hi : u ≤ 2^(j+1))
    (big : 191 < u) (ps : pass j u = true) : (⟨u, x.2, e⟩ : Cand) ∈ gen j x e acc := by
  set mm := x.1 * 3^e with hmm
  have mm0 : 0 < mm := by
    by_contra h
    have : mm = 0 := by omega
    rw [this, mul_zero] at eq; omega
  have p2 : 2^(j+1) = 2 * 2^j := by rw [pow_succ]; ring
  have kk : 2^k = 2 * 2^(k-1) := by
    conv_lhs => rw [show k = (k-1)+1 by omega, pow_succ]
    ring
  have eq' : u+1 = (2*mm) * 2^(k-1) := by rw [eq, kk]; ring
  have mmle : mm ≤ 2^j := by
    have : 2*mm ≤ (2*mm)*2^(k-1) := Nat.le_mul_of_pos_right _ (by positivity)
    omega
  have dle : k-1 ≤ j+2 := by
    by_contra h
    have h1 : 2^(j+3) ≤ 2^(k-1) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : 2^(k-1) ≤ (2*mm)*2^(k-1) := Nat.le_mul_of_pos_left _ (by omega)
    have h3 : 2^(j+3) = 8 * 2^j := by rw [pow_add]; ring
    have : 0 < 2^j := by positivity
    omega
  have upv : up (2^j) (j+2) (2*mm) = u+1 := by
    rw [eq']
    exact up_spec (2^j) (j+2) (2*mm) (k-1) dle (by omega) (by omega)
  unfold gen
  simp only [← hmm]
  have c1 : Nat.ble mm (2^j) = true := by simpa [Nat.ble_eq] using mmle
  rw [c1, cond_true, upv, Nat.add_sub_cancel]
  have c2 : (Nat.blt 191 u && Nat.blt (2^j) u && Nat.ble u (2^(j+1)) && pass j u) = true := by
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]
    exact ⟨⟨⟨big, lo⟩, hi⟩, ps⟩
  rw [c2, cond_true, mem_insertC]
  exact Or.inl rfl

lemma cands_mem (j : ℕ) (st : St) (u k e : ℕ) (x : ℕ × List ℕ)
    (hx : x ∈ prods (2^j) st.free) (he : e ≤ 1) (es : e ≤ st.s3)
    (hk : 1 ≤ k) (eq : u+1 = 2^k * (x.1 * 3^e)) (lo : 2^j < u) (hi : u ≤ 2^(j+1))
    (big : 191 < u) (ps : pass j u = true) : (⟨u, x.2, e⟩ : Cand) ∈ cands j st := by
  unfold cands
  have step : ∀ y : ℕ × List ℕ, ∀ acc : List Cand, ∀ c : Cand, c ∈ acc →
      c ∈ gen j y 0 (bif st.s3 == 0 then acc else gen j y 1 acc) := by
    intro y acc c h
    apply gen_keeps
    cases (st.s3 == 0)
    · simpa using gen_keeps j y 1 acc c h
    · simpa using h
  generalize prods (2^j) st.free = L at hx
  induction L with
  | nil => simp at hx
  | cons y L ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp hx with rfl | m
    · rcases (show e = 0 ∨ e = 1 by omega) with rfl | rfl
      · exact gen_adds j x 0 _ u k hk eq lo hi big ps
      · apply gen_keeps
        have : (st.s3 == 0) = false := by
          have : st.s3 ≠ 0 := by omega
          simpa using this
        rw [this, cond_false]
        exact gen_adds j x 1 _ u k hk eq lo hi big ps
    · exact step y _ _ (ih m)

lemma wmin_le (p : Cand → Bool) : ∀ (C : List Cand) (m : ℕ), wmin p m C ≤ m
  | [], m => by simp [wmin]
  | c :: cs, m => by
    rw [wmin]
    refine (wmin_le p cs _).trans ?_
    cases h : (p c && Nat.blt c.q m)
    · simp
    · simp only [cond_true]
      simp only [Bool.and_eq_true, Nat.blt_eq] at h
      omega

lemma wmin_mem (p : Cand → Bool) : ∀ (C : List Cand) (m : ℕ) (c : Cand), c ∈ C → p c = true →
    wmin p m C ≤ c.q
  | [], _, _, h, _ => by simp at h
  | d :: cs, m, c, h, pc => by
    rw [wmin]
    rcases List.mem_cons.mp h with rfl | h'
    · refine (wmin_le p cs _).trans ?_
      cases hb : (p c && Nat.blt c.q m)
      · simp only [cond_false]
        rw [pc, Bool.true_and, Bool.eq_false_iff] at hb
        simp only [ne_eq, Nat.blt_eq] at hb
        omega
      · simp
    · exact wmin_mem p cs _ c h' pc

lemma wmin_ge (p : Cand → Bool) (b : ℕ) : ∀ (C : List Cand) (m : ℕ), b ≤ m →
    (∀ c ∈ C, b ≤ c.q) → b ≤ wmin p m C
  | [], m, h, _ => by simpa [wmin] using h
  | c :: cs, m, h, hc => by
    rw [wmin]
    apply wmin_ge p b cs
    · cases (p c && Nat.blt c.q m)
      · simpa using h
      · simpa using hc c List.mem_cons_self
    · exact fun d hd => hc d (List.mem_cons_of_mem _ hd)

lemma gen_q (j : ℕ) (x : ℕ × List ℕ) (e : ℕ) (acc : List Cand) (c : Cand)
    (h : c ∈ gen j x e acc) : c ∈ acc ∨ 191 < c.q := by
  unfold gen at h
  simp only at h
  cases hb : Nat.ble (x.1 * 3^e) (2^j)
  · rw [hb] at h; exact Or.inl (by simpa using h)
  · rw [hb, cond_true] at h
    cases hc : (Nat.blt 191 (up (2^j) (j+2) (2*(x.1*3^e)) - 1) &&
        Nat.blt (2^j) (up (2^j) (j+2) (2*(x.1*3^e)) - 1) &&
        Nat.ble (up (2^j) (j+2) (2*(x.1*3^e)) - 1) (2^(j+1)) &&
        pass j (up (2^j) (j+2) (2*(x.1*3^e)) - 1))
    · rw [hc] at h; exact Or.inl (by simpa using h)
    · rw [hc, cond_true, mem_insertC] at h
      rcases h with rfl | h
      · simp only [Bool.and_eq_true, Nat.blt_eq] at hc
        exact Or.inr hc.1.1.1
      · exact Or.inl h

lemma cands_big (j : ℕ) (st : St) : ∀ c ∈ cands j st, 191 < c.q := by
  unfold cands
  generalize prods (2^j) st.free = L
  induction L with
  | nil => simp
  | cons y L ih =>
    intro c hc
    rw [List.foldr_cons] at hc
    rcases gen_q _ _ _ _ _ hc with h | h
    · have mid : ∀ b : Bool, ∀ acc : List Cand, c ∈ (bif b then acc else gen j y 1 acc) →
          c ∈ acc ∨ c ∈ gen j y 1 acc := by
        intro b acc m
        cases b
        · exact Or.inr (by simpa using m)
        · exact Or.inl (by simpa using m)
      rcases mid _ _ h with h1 | h1
      · exact ih c h1
      · rcases gen_q _ _ _ _ _ h1 with h' | h'
        · exact ih c h'
        · exact h'
    · exact h

lemma mulUp_div (L : List ℕ) (h : ∀ b ∈ L, 2 ≤ b) :
    wl L * (mulDown L : ℚ) = (mulUp L : ℚ) ∧ 0 < mulDown L := by
  induction L with
  | nil => simp [wl, mulDown, mulUp]
  | cons b L ih =>
    obtain ⟨e, pos⟩ := ih (fun c hc => h c (List.mem_cons_of_mem _ hc))
    have hb := h b List.mem_cons_self
    refine ⟨?_, ?_⟩
    · rw [wl_cons, mulDown, mulUp]
      have c : ((b-1 : ℕ):ℚ) = (b:ℚ)-1 := by rw [Nat.cast_sub (by omega)]; simp
      have ne : (b:ℚ)-1 ≠ 0 := by
        have : (2:ℚ) ≤ b := by exact_mod_cast hb
        intro h; linarith
      rw [Nat.cast_mul, Nat.cast_mul, c, ← e]
      unfold w
      push_cast
      field_simp
    · rw [mulDown]
      exact Nat.mul_pos (by omega) pos

/-! The invariant of a search state -/

section
variable (TN TD LN LD : ℕ)

structure Valid (st : St) (U : Finset ℕ) (A : ℕ → Finset ℕ) (e : ℕ → ℕ) : Prop where
  prime : ∀ u ∈ U, u.Prime ∧ adm u = true
  shape : ∀ u ∈ U, e u ≤ 1 ∧ ∃ k, 1 ≤ k ∧ u+1 = 2^k * ((∏ s ∈ A u, s) * 3^(e u))
  child : ∀ u ∈ U, ∀ s ∈ A u, 2 ≤ s ∧ 2*s ≤ u+1 ∧ (s ∈ U ∨ s ∈ st.free ∨ s ∈ st.new)
  disj : ∀ u ∈ U, ∀ v ∈ U, u ≠ v → Disjoint (A u) (A v)
  three : ∑ u ∈ U, e u ≤ st.s3
  lower : LN * st.Q * (∏ u ∈ U, u) < st.P * (∏ u ∈ U, (u+1)) * LD
  upper : st.P * (∏ u ∈ U, (u+1)) * TD < TN * st.Q * (∏ u ∈ U, u)

structure Inv (j : ℕ) (st : St) (U : Finset ℕ) : Prop where
  j7 : 7 ≤ j
  above : ∀ u ∈ U, 2^j < u ∧ 191 < u
  new : ∀ r ∈ st.new, 2^j < r
  res : ∀ r ∈ st.free ++ st.new, 2 ≤ r ∧ r ∉ U
  nodup : (st.free ++ st.new).Nodup

def Listed (j : ℕ) (C : List Cand) (U : Finset ℕ) (A : ℕ → Finset ℕ) (e : ℕ → ℕ) : Prop :=
  ∀ u ∈ U, u ≤ 2^(j+1) → ∃ c ∈ C, c.q = u ∧ c.l.toFinset = A u ∧ c.e = e u

lemma low_sound (st : St) (U : Finset ℕ) (A : ℕ → Finset ℕ) (e : ℕ → ℕ)
    (V : Valid TN TD LN LD st U A e) (h : low TN TD st = true) : False := by
  unfold low at h
  rw [Nat.ble_eq] at h
  have le : (∏ u ∈ U, u) ≤ ∏ u ∈ U, (u+1) :=
    Finset.prod_le_prod' (fun u _ => Nat.le_succ u)
  have a : st.P * (∏ u ∈ U, (u+1)) * TD < st.P * TD * (∏ u ∈ U, u) :=
    lt_of_lt_of_le V.upper (Nat.mul_le_mul_right _ h)
  have b : st.P * TD * (∏ u ∈ U, u) ≤ st.P * (∏ u ∈ U, (u+1)) * TD := by
    calc st.P * TD * (∏ u ∈ U, u) = st.P * (∏ u ∈ U, u) * TD := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ le)
  omega

lemma high_sound (j : ℕ) (C : List Cand) (st : St) (U : Finset ℕ) (A : ℕ → Finset ℕ)
    (e : ℕ → ℕ) (V : Valid TN TD LN LD st U A e) (I : Inv j st U) (L : Listed j C U A e)
    (Cbig : ∀ c ∈ C, 191 < c.q) (h : high LN LD j C st = true) : False := by
  classical
  set hi := 2^(j+1) with hhi
  have hibig : 191 < hi := by
    have : 2^8 ≤ 2^(j+1) := Nat.pow_le_pow_right (by omega) (by have := I.j7; omega)
    rw [hhi]; omega
  have two : ∀ u ∈ U, 2 ≤ u := fun u hu => (V.prime u hu).1.two_le
  set bnd := fun r => max (wmin (fun c => c.l.contains r) (hi+1) C) (2*r-1) with hbnd
  set bnew := fun r : ℕ => max (hi+1) (2*r-1) with hbnew
  set b3 := wmin (fun c => c.e == 1) (hi+1) C with hb3
  set M := (C.filter (fun c => c.l.isEmpty && c.e == 0)).map Cand.q with hM
  have bs_eq : bounds j C st = st.free.map bnd ++ st.new.map bnew ++
      List.replicate st.s3 b3 ++ M ++ mers hi := rfl
  have b3two : 2 ≤ b3 := by
    have : 2 ≤ b3 := wmin_ge _ 2 C (hi+1) (by omega)
      (fun c hc => by have := Cbig c hc; omega)
    exact this
  have bnd2 : ∀ r ∈ st.free, 2 ≤ bnd r := by
    intro r hr
    have := (I.res r (List.mem_append_left _ hr)).1
    exact le_trans (by omega : 2 ≤ 2*r-1) (le_max_right _ _)
  have bnew2 : ∀ r ∈ st.new, 2 ≤ bnew r := fun r _ =>
    le_trans (by omega : 2 ≤ hi+1) (le_max_left _ _)
  have M2 : ∀ b ∈ M, 2 ≤ b := by
    intro b hb
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb
    have := Cbig c (List.mem_filter.mp hc).1
    omega
  have mers2 : ∀ b ∈ mers hi, 2 ≤ b := by
    intro b hb
    have := (List.mem_filter.mp hb).2
    rw [Nat.blt_eq] at this
    omega
  have bs2 : ∀ b ∈ bounds j C st, 2 ≤ b := by
    intro b hb
    rw [bs_eq] at hb
    simp only [List.mem_append] at hb
    rcases hb with (((h1 | h2) | h3) | h4) | h5
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h1; exact bnd2 r hr
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h2; exact bnew2 r hr
    · rw [List.eq_of_mem_replicate h3]; exact b3two
    · exact M2 b h4
    · exact mers2 b h5
  -- the frontier
  set F := U.filter (fun u => Disjoint (A u) U) with hF
  have FU : F ⊆ U := filter_subset _ _
  have front := frontier A U two (fun u hu s hs => ⟨(V.child u hu s hs).1, (V.child u hu s hs).2.1⟩)
    V.disj
  set F1 := F.filter (fun u => ∃ r ∈ st.free, r ∈ A u) with hF1
  set F2 := F.filter (fun u => ∃ r ∈ st.new, r ∈ A u) with hF2
  set F3 := F.filter (fun u => e u = 1) with hF3
  set F4 := F.filter (fun u => A u = ∅ ∧ e u = 0 ∧ u ≤ hi) with hF4
  set F5 := F.filter (fun u => A u = ∅ ∧ e u = 0 ∧ hi < u ∧ u ∈ mers hi) with hF5
  set F6 := F.filter (fun u => A u = ∅ ∧ e u = 0 ∧ hi < u ∧ u ∉ mers hi) with hF6
  have Ftwo : ∀ G : Finset ℕ, G ⊆ F → ∀ u ∈ G, 2 ≤ u := fun G hG u hu => two u (FU (hG hu))
  have cover : F ⊆ F1 ∪ F2 ∪ F3 ∪ F4 ∪ F5 ∪ F6 := by
    intro u hu
    have uU := FU hu
    have dj := (mem_filter.mp hu).2
    simp only [mem_union]
    by_cases hA : A u = ∅
    · have e1 := (V.shape u uU).1
      by_cases h1 : e u = 1
      · exact Or.inl (Or.inl (Or.inl (Or.inr (mem_filter.mpr ⟨hu, h1⟩))))
      have h0 : e u = 0 := by omega
      by_cases hu' : u ≤ hi
      · exact Or.inl (Or.inl (Or.inr (mem_filter.mpr ⟨hu, hA, h0, hu'⟩)))
      by_cases hm : u ∈ mers hi
      · exact Or.inl (Or.inr (mem_filter.mpr ⟨hu, hA, h0, by omega, hm⟩))
      · exact Or.inr (mem_filter.mpr ⟨hu, hA, h0, by omega, hm⟩)
    · obtain ⟨s, hs⟩ := Finset.nonempty_iff_ne_empty.mpr hA
      have sU : s ∉ U := Finset.disjoint_left.mp dj hs
      rcases (V.child u uU s hs).2.2 with h | h | h
      · exact absurd h sU
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (mem_filter.mpr ⟨hu, s, h, hs⟩)))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_filter.mpr ⟨hu, s, h, hs⟩)))))
  have card1 : ∀ r, (F.filter (fun u => r ∈ A u)).card ≤ 1 := by
    intro r
    rw [card_le_one]
    intro a ha b hb
    by_contra ne
    obtain ⟨aF, ar⟩ := mem_filter.mp ha
    obtain ⟨bF, br⟩ := mem_filter.mp hb
    exact Finset.disjoint_left.mp (V.disj a (FU aF) b (FU bF) ne) ar br
  have B1 : ∏ u ∈ F1, w u ≤ wl (st.free.map bnd) := by
    apply cover_resources A bnd F st.free bnd2 (fun r _ => card1 r) ?_ F1
      (filter_subset _ _) (Ftwo F1 (filter_subset _ _)) (fun u hu => (mem_filter.mp hu).2)
    intro r hr u hu rA
    have uU := FU hu
    have c := V.child u uU r rA
    have low : 2*r-1 ≤ u := by omega
    refine max_le ?_ low
    by_cases hu' : u ≤ hi
    · obtain ⟨c, hc, cq, cl, _⟩ := L u uU hu'
      rw [← cq]
      apply wmin_mem _ C _ c hc
      rw [← cl, List.mem_toFinset] at rA
      simpa using rA
    · exact (wmin_le _ C _).trans (by omega)
  have B2 : ∏ u ∈ F2, w u ≤ wl (st.new.map bnew) := by
    apply cover_resources A bnew F st.new bnew2 (fun r _ => card1 r) ?_ F2
      (filter_subset _ _) (Ftwo F2 (filter_subset _ _)) (fun u hu => (mem_filter.mp hu).2)
    intro r hr u hu rA
    have uU := FU hu
    have c := V.child u uU r rA
    have rj := I.new r hr
    have p2 : hi = 2 * 2^j := by rw [hhi, pow_succ]; ring
    exact max_le (by omega) (by omega)
  have B3 : ∏ u ∈ F3, w u ≤ wl (List.replicate st.s3 b3) := by
    rw [wl_replicate]
    apply cover_card F3 st.s3 b3 b3two
    · have a : F3.card = ∑ u ∈ F3, e u := by
        rw [card_eq_sum_ones]
        exact sum_congr rfl (fun u hu => ((mem_filter.mp hu).2).symm)
      rw [a]
      exact (sum_le_sum_of_subset (fun u hu => FU (mem_filter.mp hu).1)).trans V.three
    · intro u hu
      obtain ⟨uF, h1⟩ := mem_filter.mp hu
      have uU := FU uF
      by_cases hu' : u ≤ hi
      · obtain ⟨c, hc, cq, _, ce⟩ := L u uU hu'
        rw [← cq]
        apply wmin_mem _ C _ c hc
        simp [ce, h1]
      · exact (wmin_le _ C _).trans (by omega)
  have B4 : ∏ u ∈ F4, w u ≤ wl M := by
    apply cover_list M F4 M2
    intro u hu
    obtain ⟨uF, hA, h0, hu'⟩ := mem_filter.mp hu
    obtain ⟨c, hc, cq, cl, ce⟩ := L u (FU uF) hu'
    refine List.mem_map.mpr ⟨c, List.mem_filter.mpr ⟨hc, ?_⟩, cq⟩
    rw [hA, List.toFinset_eq_empty_iff] at cl
    simp [cl, ce, h0]
  have B5 : ∏ u ∈ F5, w u ≤ wl (mers hi) :=
    cover_list (mers hi) F5 mers2 (fun u hu => (mem_filter.mp hu).2.2.2.2)
  have B6 : ∏ u ∈ F6, w u ≤ 1 + 8/(2:ℚ)^61 := by
    apply mersenne_tail F6 61 le_rfl
    intro u hu
    obtain ⟨uF, hA, h0, big, nm⟩ := mem_filter.mp hu
    have uU := FU uF
    obtain ⟨k, _, ek⟩ := (V.shape u uU).2
    rw [hA, h0, prod_empty, pow_zero, mul_one, mul_one] at ek
    refine ⟨k, ?_, ek⟩
    by_contra small
    have k8 : 8 ≤ k := by
      by_contra h
      have : 2^k ≤ 2^7 := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have uk : u = 2^k - 1 := by omega
    rcases mersenne_small k (by omega) k8 with h | ⟨d, hd, lt, dv⟩
    · apply nm
      refine List.mem_filter.mpr ⟨?_, by simpa [Nat.blt_eq] using big⟩
      rw [uk]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl <;> decide
    · rw [← uk] at lt dv
      rcases (Nat.dvd_prime (V.prime u uU).1).mp dv with h | h
      · subst h; simp at hd
      · omega
  have U2 : ∀ G : Finset ℕ, G ⊆ F → ∀ H : Finset ℕ, H ⊆ F → ∀ u ∈ G ∪ H, 2 ≤ u := by
    intro G hG H hH u hu
    rcases mem_union.mp hu with h | h
    · exact Ftwo G hG u h
    · exact Ftwo H hH u h
  have s1 : F1 ⊆ F := filter_subset _ _
  have s2 : F2 ⊆ F := filter_subset _ _
  have s3' : F3 ⊆ F := filter_subset _ _
  have s4 : F4 ⊆ F := filter_subset _ _
  have s5 : F5 ⊆ F := filter_subset _ _
  have s6 : F6 ⊆ F := filter_subset _ _
  have s12 := union_subset s1 s2
  have s123 := union_subset s12 s3'
  have s1234 := union_subset s123 s4
  have s12345 := union_subset s1234 s5
  have T : ∀ G : Finset ℕ, G ⊆ F → 0 ≤ ∏ u ∈ G, w u := fun G hG =>
    prod_w_nonneg G (Ftwo G hG)
  have W1 : ∀ l : List ℕ, (∀ b ∈ l, 2 ≤ b) → 0 ≤ wl l := fun l hl =>
    le_trans zero_le_one (one_le_wl l hl)
  have m1 : ∀ b ∈ st.free.map bnd, 2 ≤ b := fun b hb => by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hb; exact bnd2 r hr
  have m2 : ∀ b ∈ st.new.map bnew, 2 ≤ b := fun b hb => by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hb; exact bnew2 r hr
  have m3 : ∀ b ∈ List.replicate st.s3 b3, 2 ≤ b := fun b hb => by
    rw [List.eq_of_mem_replicate hb]; exact b3two
  have total : ∏ u ∈ F, w u ≤ wl (bounds j C st) * (1 + 8/(2:ℚ)^61) := by
    have c1 := cover_union _ F6 F (U2 _ s12345 _ s6) cover
    have c2 := cover_union _ F5 _ (U2 _ s1234 _ s5) (Subset.rfl : F1 ∪ F2 ∪ F3 ∪ F4 ∪ F5 ⊆ _)
    have c3 := cover_union _ F4 _ (U2 _ s123 _ s4) (Subset.rfl : F1 ∪ F2 ∪ F3 ∪ F4 ⊆ _)
    have c4 := cover_union _ F3 _ (U2 _ s12 _ s3') (Subset.rfl : F1 ∪ F2 ∪ F3 ⊆ _)
    have c5 := cover_union _ F2 _ (U2 _ s1 _ s2) (Subset.rfl : F1 ∪ F2 ⊆ _)
    have d5 : ∏ u ∈ F1 ∪ F2, w u ≤ wl (st.free.map bnd) * wl (st.new.map bnew) :=
      c5.trans (mul_le_mul B1 B2 (T _ s2) (W1 _ m1))
    have e5 : 0 ≤ wl (st.free.map bnd) * wl (st.new.map bnew) := mul_nonneg (W1 _ m1) (W1 _ m2)
    have d4 := c4.trans (mul_le_mul d5 B3 (T _ s3') e5)
    have e4 := mul_nonneg e5 (W1 _ m3)
    have d3 := c3.trans (mul_le_mul d4 B4 (T _ s4) e4)
    have e3 := mul_nonneg e4 (W1 _ M2)
    have d2 := c2.trans (mul_le_mul d3 B5 (T _ s5) e3)
    have e2 := mul_nonneg e3 (W1 _ mers2)
    have d1 := c1.trans (mul_le_mul d2 B6 (T _ s6) e2)
    rw [bs_eq]
    simp only [wl_append]
    exact d1
  have ratio := front.trans total
  -- back to natural numbers
  obtain ⟨wq, dpos⟩ := mulUp_div (bounds j C st) bs2
  have prodq : (∏ u ∈ U, (((u:ℚ)+1)/u)) =
      ((∏ u ∈ U, (u+1) : ℕ) : ℚ) / ((∏ u ∈ U, u : ℕ) : ℚ) := by
    rw [prod_div_distrib]; push_cast; rfl
  have upos : 0 < ∏ u ∈ U, u := prod_pos (fun u hu => by have := two u hu; omega)
  have uposq : (0:ℚ) < ((∏ u ∈ U, u : ℕ) : ℚ) := by exact_mod_cast upos
  rw [prodq, div_le_iff₀ uposq] at ratio
  have dq : (0:ℚ) < (mulDown (bounds j C st) : ℚ) := by exact_mod_cast dpos
  have tailq : (1 + 8/(2:ℚ)^61) = (((2^58+1 : ℕ)) : ℚ) / ((2^58 : ℕ) : ℚ) := by
    push_cast; norm_num
  have key : (∏ u ∈ U, (u+1)) * (mulDown (bounds j C st) * 2^58) ≤
      (mulUp (bounds j C st) * (2^58+1)) * (∏ u ∈ U, u) := by
    have c := mul_le_mul_of_nonneg_right ratio
      (show (0:ℚ) ≤ (mulDown (bounds j C st) : ℚ) * ((2^58 : ℕ) : ℚ) by positivity)
    have r : wl (bounds j C st) * (1 + 8/(2:ℚ)^61) * ((∏ u ∈ U, u : ℕ) : ℚ) *
        ((mulDown (bounds j C st) : ℚ) * ((2^58 : ℕ) : ℚ)) =
        ((mulUp (bounds j C st) : ℚ) * ((2^58+1 : ℕ) : ℚ)) * ((∏ u ∈ U, u : ℕ) : ℚ) := by
      rw [tailq, ← wq]
      have : ((2^58 : ℕ) : ℚ) ≠ 0 := by positivity
      field_simp
    rw [r] at c
    exact_mod_cast c
  unfold high at h
  simp only [Nat.ble_eq] at h
  set n := mulUp (bounds j C st) * (2^58+1) with hn
  set d := mulDown (bounds j C st) * 2^58 with hd
  have d0 : 0 < d := Nat.mul_pos dpos (by positivity)
  have c1 : LN * st.Q * (∏ u ∈ U, u) * d < st.P * (∏ u ∈ U, (u+1)) * LD * d :=
    Nat.mul_lt_mul_of_pos_right V.lower d0
  have c2 : st.P * (∏ u ∈ U, (u+1)) * LD * d ≤ st.P * n * LD * (∏ u ∈ U, u) := by
    calc st.P * (∏ u ∈ U, (u+1)) * LD * d
        = (st.P * LD) * ((∏ u ∈ U, (u+1)) * d) := by ring
      _ ≤ (st.P * LD) * (n * ∏ u ∈ U, u) := Nat.mul_le_mul_left _ key
      _ = _ := by ring
  have c3 : st.P * n * LD * (∏ u ∈ U, u) ≤ LN * st.Q * d * (∏ u ∈ U, u) :=
    Nat.mul_le_mul_right _ h
  have : LN * st.Q * (∏ u ∈ U, u) * d = LN * st.Q * d * (∏ u ∈ U, u) := by ring
  omega

lemma node_sound (next : St → Bool) (j : ℕ)
    (hnext : ∀ st U A e, next st = true → Valid TN TD LN LD st U A e → Inv (j+1) st U → False) :
    ∀ f C st U A e, node TN TD LN LD next j f C st = true → Valid TN TD LN LD st U A e →
      Inv j st U → Listed j C U A e → (∀ c ∈ C, 191 < c.q ∧ 2^j < c.q) → False := by
  intro f
  induction f with
  | zero => intro C st U A e h; simp [node] at h
  | succ f ih =>
    intro C st U A e h V I L Cbig
    rw [node.eq_def] at h
    simp only at h
    cases hl : low TN TD st
    swap
    · exact low_sound TN TD LN LD st U A e V hl
    rw [hl, cond_false] at h
    cases hh : high LN LD j C st
    swap
    · exact high_sound TN TD LN LD j C st U A e V I L (fun c hc => (Cbig c hc).1) hh
    rw [hh, cond_false] at h
    cases C with
    | nil =>
      simp only at h
      have above : ∀ u ∈ U, 2^(j+1) < u := by
        intro u hu
        by_contra bad
        obtain ⟨c, hc, _⟩ := L u hu (by omega)
        simp at hc
      refine hnext _ U A e h ?_ ?_
      · refine ⟨V.prime, V.shape, ?_, V.disj, V.three, V.lower, V.upper⟩
        intro u hu s hs
        obtain ⟨a, b, c⟩ := V.child u hu s hs
        refine ⟨a, b, ?_⟩
        simp only [List.mem_append, List.not_mem_nil, or_false]
        exact c
      · refine ⟨by have := I.j7; omega, fun u hu => ⟨above u hu, (I.above u hu).2⟩,
          by simp, ?_, ?_⟩
        · intro r hr
          simp only [List.append_nil] at hr
          exact I.res r hr
        · simpa using I.nodup
    | cons c cs =>
      simp only at h
      cases h1 : node TN TD LN LD next j f cs st
      · rw [h1] at h; simp at h
      rw [h1, cond_true] at h
      have csbig : ∀ d ∈ cs, 191 < d.q ∧ 2^j < d.q := fun d hd =>
        Cbig d (List.mem_cons_of_mem _ hd)
      by_cases m : c.q ∈ U ∧ c.l.toFinset = A c.q ∧ c.e = e c.q
      swap
      · refine ih cs st U A e h1 V I ?_ csbig
        intro u hu le
        obtain ⟨d, hd, dq, dl, de⟩ := L u hu le
        rcases List.mem_cons.mp hd with rfl | hd'
        · exact absurd (show d.q ∈ U ∧ d.l.toFinset = A d.q ∧ d.e = e d.q from
            by rw [dq]; exact ⟨hu, dl, de⟩) m
        · exact ⟨d, hd', dq, dl, de⟩
      obtain ⟨qU, cl, ce⟩ := m
      set q := c.q with hq
      set U' := U.erase q with hU'
      have inU : ∀ u ∈ U', u ∈ U := fun u hu => mem_of_mem_erase hu
      have ins : insert q U' = U := insert_erase qU
      have qn : q ∉ U' := notMem_erase _ _
      have pu : ∏ u ∈ U, u = q * ∏ u ∈ U', u := (mul_prod_erase U (fun u => u) qU).symm
      have pu1 : ∏ u ∈ U, (u+1) = (q+1) * ∏ u ∈ U', (u+1) :=
        (mul_prod_erase U (fun u => u+1) qU).symm
      have se : ∑ u ∈ U, e u = e q + ∑ u ∈ U', e u := (add_sum_erase U e qU).symm
      have qj : 2^j < q := (I.above q qU).1
      have notq : ∀ r ∈ st.free ++ st.new, r ≠ q := by
        intro r hr h
        exact (I.res r hr).2 (h ▸ qU)
      have V' : Valid TN TD LN LD (incl st c) U' A e := by
        refine ⟨fun u hu => V.prime u (inU u hu), fun u hu => V.shape u (inU u hu), ?_,
          fun u hu v hv => V.disj u (inU u hu) v (inU v hv), ?_, ?_, ?_⟩
        · intro u hu s hs
          obtain ⟨a, b, d⟩ := V.child u (inU u hu) s hs
          refine ⟨a, b, ?_⟩
          have sq : s ∉ A q := fun bad =>
            Finset.disjoint_left.mp (V.disj u (inU u hu) q qU (ne_of_mem_erase hu)) hs bad
          rcases d with d | d | d
          · by_cases h : s = q
            · exact Or.inr (Or.inr (h ▸ List.mem_cons_self))
            · exact Or.inl (mem_erase.mpr ⟨h, d⟩)
          · refine Or.inr (Or.inl (List.mem_filter.mpr ⟨d, ?_⟩))
            rw [← cl, List.mem_toFinset] at sq
            simpa using sq
          · exact Or.inr (Or.inr (List.mem_cons_of_mem _ d))
        · have := V.three
          rw [se] at this
          show ∑ u ∈ U', e u ≤ st.s3 - c.e
          omega
        · have := V.lower
          rw [pu, pu1] at this
          show LN * (st.Q * q) * (∏ u ∈ U', u) < st.P * (q+1) * (∏ u ∈ U', (u+1)) * LD
          calc LN * (st.Q * q) * (∏ u ∈ U', u) = LN * st.Q * (q * ∏ u ∈ U', u) := by ring
            _ < _ := this
            _ = _ := by ring
        · have := V.upper
          rw [pu, pu1] at this
          show st.P * (q+1) * (∏ u ∈ U', (u+1)) * TD < TN * (st.Q * q) * (∏ u ∈ U', u)
          calc st.P * (q+1) * (∏ u ∈ U', (u+1)) * TD
              = st.P * ((q+1) * ∏ u ∈ U', (u+1)) * TD := by ring
            _ < _ := this
            _ = _ := by ring
      have I' : Inv j (incl st c) U' := by
        refine ⟨I.j7, fun u hu => I.above u (inU u hu), ?_, ?_, ?_⟩
        · intro r hr
          rcases List.mem_cons.mp hr with rfl | h
          · exact qj
          · exact I.new r h
        · intro r hr
          rcases List.mem_append.mp hr with h | h
          · have h' := List.mem_append_left st.new (List.mem_filter.mp h).1
            exact ⟨(I.res r h').1, fun x => (I.res r h').2 (inU r x)⟩
          rcases List.mem_cons.mp h with h | h
          · rw [h]
            exact ⟨(V.prime q qU).1.two_le, qn⟩
          · have h' := List.mem_append_right st.free h
            exact ⟨(I.res r h').1, fun x => (I.res r h').2 (inU r x)⟩
        · show (st.free.filter (fun x => !(c.l.contains x)) ++ q :: st.new).Nodup
          have nd := List.nodup_append.mp I.nodup
          refine List.nodup_append.mpr ⟨nd.1.filter _, List.nodup_cons.mpr ⟨?_, nd.2.1⟩, ?_⟩
          · exact fun h => notq q (List.mem_append_right _ h) rfl
          · intro a ha b hb
            have af := (List.mem_filter.mp ha).1
            rcases List.mem_cons.mp hb with h | h
            · rw [h]; exact notq a (List.mem_append_left _ af)
            · exact nd.2.2 a af b h
      refine ih _ (incl st c) U' A e h V' I' ?_ (fun d hd => csbig d (List.mem_filter.mp hd).1)
      intro u hu le
      have uU := inU u hu
      obtain ⟨d, hd, dq, dl, de⟩ := L u uU le
      rcases List.mem_cons.mp hd with rfl | hd'
      · exact absurd dq.symm (ne_of_mem_erase hu)
      refine ⟨d, List.mem_filter.mpr ⟨hd', ?_⟩, dq, dl, de⟩
      unfold compat
      rw [Bool.and_eq_true, List.all_eq_true, Nat.ble_eq]
      constructor
      · intro x hx
        have xu : x ∈ A u := by rw [← dl, List.mem_toFinset]; exact hx
        have : x ∉ A q := fun bad =>
          Finset.disjoint_left.mp (V.disj u uU q qU (ne_of_mem_erase hu)) xu bad
        rw [← cl, List.mem_toFinset] at this
        simpa using this
      · have h3 := V.three
        rw [se] at h3
        have : e u ≤ ∑ u ∈ U', e u := single_le_sum (fun _ _ => Nat.zero_le _) hu
        show d.e ≤ st.s3 - c.e
        omega

lemma cands_lo (j : ℕ) (st : St) : ∀ c ∈ cands j st, 2^j < c.q := by
  have gl : ∀ x e acc c, c ∈ gen j x e acc → c ∈ acc ∨ 2^j < c.q := by
    intro x e acc c h
    unfold gen at h
    simp only at h
    cases hb : Nat.ble (x.1 * 3^e) (2^j)
    · rw [hb] at h; exact Or.inl (by simpa using h)
    · rw [hb, cond_true] at h
      cases hc : (Nat.blt 191 (up (2^j) (j+2) (2*(x.1*3^e)) - 1) &&
          Nat.blt (2^j) (up (2^j) (j+2) (2*(x.1*3^e)) - 1) &&
          Nat.ble (up (2^j) (j+2) (2*(x.1*3^e)) - 1) (2^(j+1)) &&
          pass j (up (2^j) (j+2) (2*(x.1*3^e)) - 1))
      · rw [hc] at h; exact Or.inl (by simpa using h)
      · rw [hc, cond_true, mem_insertC] at h
        rcases h with rfl | h
        · simp only [Bool.and_eq_true, Nat.blt_eq] at hc
          exact Or.inr hc.1.1.2
        · exact Or.inl h
  unfold cands
  generalize prods (2^j) st.free = L
  induction L with
  | nil => simp
  | cons y L ih =>
    intro c hc
    rw [List.foldr_cons] at hc
    rcases gl _ _ _ _ hc with h | h
    · have mid : ∀ b : Bool, ∀ acc : List Cand, c ∈ (bif b then acc else gen j y 1 acc) →
          c ∈ acc ∨ c ∈ gen j y 1 acc := by
        intro b acc m
        cases b
        · exact Or.inr (by simpa using m)
        · exact Or.inl (by simpa using m)
      rcases mid _ _ h with h1 | h1
      · exact ih c h1
      · rcases gl _ _ _ _ h1 with h' | h'
        · exact ih c h'
        · exact h'
    · exact h

lemma go_sound : ∀ n j st U A e, go TN TD LN LD n j st = true →
    Valid TN TD LN LD st U A e → Inv j st U → False := by
  intro n
  induction n with
  | zero => intro j st U A e h; simp [go] at h
  | succ n ih =>
    intro j st U A e h V I
    rw [go] at h
    refine node_sound TN TD LN LD (go TN TD LN LD n (j+1)) j
      (fun st U A e => ih (j+1) st U A e) _ _ st U A e h V I ?_
      (fun c hc => ⟨cands_big j st c hc, cands_lo j st c hc⟩)
    intro u uU le
    obtain ⟨e1, k, k1, ek⟩ := V.shape u uU
    have above := I.above u uU
    -- the successor of u uses only the old resources
    have sub : A u ⊆ st.free.toFinset := by
      intro s hs
      obtain ⟨_, half, c⟩ := V.child u uU s hs
      have p2 : 2^(j+1) = 2 * 2^j := by rw [pow_succ]; ring
      rcases c with c | c | c
      · have := (I.above s c).1; omega
      · exact List.mem_toFinset.mpr c
      · have := I.new s c; omega
    set l := st.free.filter (fun x => decide (x ∈ A u)) with hl
    have nd : st.free.Nodup := (List.nodup_append.mp I.nodup).1
    have lt : l.toFinset = A u := by
      ext x
      rw [hl, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
      exact ⟨fun h => h.2, fun h => ⟨List.mem_toFinset.mp (sub h), h⟩⟩
    have lprod : l.prod = ∏ s ∈ A u, s := by
      rw [← lt, List.prod_toFinset (fun s => s) (by rw [hl]; exact nd.filter _)]
      simp
    have es : e u ≤ st.s3 :=
      le_trans (single_le_sum (fun _ _ => Nat.zero_le _) uU) V.three
    have mm : (∏ s ∈ A u, s) * 3^(e u) ≤ 2^j := by
      have p2 : 2^(j+1) = 2 * 2^j := by rw [pow_succ]; ring
      have : 2 * ((∏ s ∈ A u, s) * 3^(e u)) ≤ 2^k * ((∏ s ∈ A u, s) * 3^(e u)) := by
        apply Nat.mul_le_mul_right
        calc 2 = 2^1 := rfl
          _ ≤ 2^k := Nat.pow_le_pow_right (by omega) k1
      omega
    have lle : l.prod ≤ 2^j := by
      rw [lprod]
      exact le_trans (Nat.le_mul_of_pos_right _ (by positivity)) mm
    have pm := prods_mem (2^j) st.free l (by rw [hl]; exact List.filter_sublist)
      (fun r hr => le_trans (by omega) (I.res r (List.mem_append_left _ hr)).1) lle
    have ps : pass j u = true :=
      pass_of_prime (V.prime u uU).1 (by omega) (V.prime u uU).2 le
    refine ⟨⟨u, l, e u⟩, ?_, rfl, lt, rfl⟩
    exact cands_mem j st u k (e u) (l.prod, l) pm e1 es k1
      (by show u+1 = 2^k * (l.prod * 3^(e u)); rw [lprod]; exact ek)
      above.1 le above.2 ps

end

end OMA.P04

namespace OMA.P04

/-! Versions of the search built from recursors, which the kernel evaluates quickly -/

def force {α : Type} (n : ℕ) (k : ℕ → α) : α :=
  match n with
  | 0 => k 0
  | m+1 => k (m+1)

noncomputable def rfold {α β : Type} (z : β) (f : α → β → β) (l : List α) : β :=
  List.rec (motive := fun _ => β) z (fun x _ ih => f x ih) l

noncomputable def elemF (x : ℕ) (l : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun y _ ih => bif Nat.beq x y then true else ih) l

noncomputable def forceLF {α : Type} (l : List ℕ) : (List ℕ → α) → α :=
  List.rec (motive := fun _ => (List ℕ → α) → α) (fun k => k [])
    (fun x _ ih k => force x (fun x => ih (fun xs => k (x :: xs)))) l

noncomputable def forceCF {α : Type} (l : List Cand) : (List Cand → α) → α :=
  List.rec (motive := fun _ => (List Cand → α) → α) (fun k => k [])
    (fun c _ ih k => ih (fun cs => k (c :: cs))) l

noncomputable def pmF (m : ℕ) (f : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1)
    (fun _ ih e => bif Nat.beq e 0 then 1 else
      force (ih (Nat.div e 256)) (fun h =>
        Nat.mod (Nat.mul (Nat.pow h 256) (Nat.pow 3 (Nat.mod e 256))) m)) f

noncomputable def upF (B : ℕ) (f : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun v => v)
    (fun _ ih v => bif Nat.blt B v then v else force (Nat.mul 2 v) ih) f

noncomputable def prodsF (B : ℕ) (rs : List ℕ) : List (ℕ × List ℕ) :=
  rfold [(1, [])] (fun r t =>
    rfold
      (rfold [] (fun x acc =>
        force (Nat.mul r x.1) (fun m => bif Nat.ble m B then (m, r :: x.2) :: acc else acc)) t)
      (fun x acc => x :: acc) t) rs

noncomputable def insertF (c : Cand) (l : List Cand) : List Cand :=
  List.rec (motive := fun _ => List Cand) [c]
    (fun d ds ih => bif Nat.ble c.q d.q then c :: d :: ds else forceCF ih (fun t => d :: t)) l

noncomputable def passF (j q : ℕ) : Bool :=
  adm q && !(force (Nat.gcd q primorial) (coarse q)) &&
    Nat.beq (pmF q (Nat.add (Nat.div j 8) 2) (Nat.sub q 1)) 1

noncomputable def genF (j : ℕ) (x : ℕ × List ℕ) (e : ℕ) (acc : List Cand) : List Cand :=
  force (Nat.mul x.1 (Nat.pow 3 e)) (fun mm =>
  bif Nat.ble mm (Nat.pow 2 j) then
    force (Nat.sub (upF (Nat.pow 2 j) (Nat.add j 2) (Nat.mul 2 mm)) 1) (fun q =>
    bif Nat.blt 191 q && Nat.blt (Nat.pow 2 j) q && Nat.ble q (Nat.pow 2 (Nat.add j 1)) &&
        passF j q then
      forceCF (insertF ⟨q, x.2, e⟩ acc) id
    else acc)
  else acc)

noncomputable def candsF (j : ℕ) (st : St) : List Cand :=
  rfold [] (fun x acc => genF j x 0 (bif Nat.beq st.s3 0 then acc else genF j x 1 acc))
    (prodsF (Nat.pow 2 j) st.free)

noncomputable def wminF (p : Cand → Bool) (C : List Cand) : ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) (fun m => m)
    (fun c _ ih m => force (bif p c && Nat.blt c.q m then c.q else m) ih) C

noncomputable def maxF (a b : ℕ) : ℕ := bif Nat.ble a b then b else a

noncomputable def repF (b n : ℕ) (t : List ℕ) : List ℕ :=
  Nat.rec (motive := fun _ => List ℕ) t (fun _ ih => b :: ih) n

noncomputable def mersF (h : ℕ) (t : List ℕ) : List ℕ :=
  rfold t (fun x acc => bif Nat.blt h x then x :: acc else acc)
    [8191, 131071, 524287, 2147483647]

noncomputable def boundsF (j : ℕ) (C : List Cand) (st : St) : List ℕ :=
  force (Nat.add (Nat.pow 2 (Nat.add j 1)) 1) (fun h1 =>
  rfold
    (rfold
      (repF (wminF (fun c => Nat.beq c.e 1) C h1) st.s3
        (rfold (mersF (Nat.pow 2 (Nat.add j 1)) [])
          (fun c acc => bif (List.rec (motive := fun _ => Bool) true (fun _ _ _ => false) c.l)
              && Nat.beq c.e 0 then c.q :: acc else acc) C))
      (fun r acc => maxF h1 (Nat.sub (Nat.mul 2 r) 1) :: acc) st.new)
    (fun r acc => maxF (wminF (fun c => elemF r c.l) C h1) (Nat.sub (Nat.mul 2 r) 1) :: acc)
    st.free)

noncomputable def mulUpF (l : List ℕ) : ℕ :=
  rfold 1 (fun b a => Nat.mul (Nat.add b 1) a) l

noncomputable def mulDownF (l : List ℕ) : ℕ :=
  rfold 1 (fun b a => Nat.mul (Nat.sub b 1) a) l

section
variable (TN TD LN LD : ℕ)

noncomputable def lowF (st : St) : Bool := Nat.ble (Nat.mul TN st.Q) (Nat.mul st.P TD)

noncomputable def highF (j : ℕ) (C : List Cand) (st : St) : Bool :=
  forceLF (boundsF j C st) (fun bs =>
    Nat.ble (Nat.mul (Nat.mul st.P (Nat.mul (mulUpF bs) 288230376151711745)) LD)
      (Nat.mul (Nat.mul LN st.Q) (Nat.mul (mulDownF bs) 288230376151711744)))

noncomputable def compatF (c : Cand) (s : ℕ) (d : Cand) : Bool :=
  rfold true (fun x a => bif elemF x c.l then false else a) d.l && Nat.ble d.e s

noncomputable def filterF (c : Cand) (s : ℕ) (cs : List Cand) : List Cand :=
  rfold [] (fun d acc => bif compatF c s d then d :: acc else acc) cs

noncomputable def inclF (st : St) (c : Cand) : St :=
  ⟨Nat.mul st.P (Nat.add c.q 1), Nat.mul st.Q c.q,
    rfold [] (fun x acc => bif elemF x c.l then acc else x :: acc) st.free, c.q :: st.new,
    Nat.sub st.s3 c.e⟩

noncomputable def forceSF {α : Type} (st : St) (k : St → α) : α :=
  force st.P (fun P => force st.Q (fun Q => force st.s3 (fun s =>
    forceLF st.free (fun F => forceLF st.new (fun N => k ⟨P, Q, F, N, s⟩)))))

noncomputable def nextSt (st : St) : St :=
  ⟨st.P, st.Q, rfold st.new (fun x a => x :: a) st.free, [], st.s3⟩

noncomputable def nodeF (next : St → Bool) (j : ℕ) (f : ℕ) : List Cand → St → Bool :=
  Nat.rec (motive := fun _ => List Cand → St → Bool) (fun _ _ => false)
    (fun _ ih C st =>
      bif lowF TN TD st then true
      else bif highF LN LD j C st then true
      else List.rec (motive := fun _ => Bool)
        (forceSF (nextSt st) next)
        (fun c cs _ =>
          bif ih cs st then
            forceCF (filterF c (Nat.sub st.s3 c.e) cs) (fun C' =>
              forceSF (inclF st c) (ih C'))
          else false) C) f

noncomputable def lenF (l : List Cand) : ℕ := rfold 0 (fun _ n => Nat.add n 1) l

noncomputable def goF (n : ℕ) : ℕ → St → Bool :=
  Nat.rec (motive := fun _ => ℕ → St → Bool) (fun _ _ => false)
    (fun _ ih j st => forceCF (candsF j st) (fun C =>
      force (Nat.add j 1) (fun j' => nodeF TN TD LN LD (ih j') j (Nat.add (lenF C) 1) C st))) n

/-! Equality with the readable versions -/

lemma force_eq {α : Type} (n : ℕ) (k : ℕ → α) : force n k = k n := by cases n <;> rfl

lemma forceLF_eq {α : Type} : ∀ (l : List ℕ) (k : List ℕ → α), forceLF l k = k l
  | [], _ => rfl
  | x :: xs, k => by
    show force x (fun x => forceLF xs (fun xs => k (x :: xs))) = _
    rw [force_eq, forceLF_eq xs]

lemma forceCF_eq {α : Type} : ∀ (l : List Cand) (k : List Cand → α), forceCF l k = k l
  | [], _ => rfl
  | c :: cs, k => by
    show forceCF cs (fun cs => k (c :: cs)) = _
    rw [forceCF_eq cs]

lemma elemF_eq (x : ℕ) : ∀ l : List ℕ, elemF x l = l.contains x
  | [] => rfl
  | y :: ys => by
    show (bif Nat.beq x y then true else elemF x ys) = _
    rw [elemF_eq x ys, List.contains_cons]
    have : Nat.beq x y = (x == y) := by
      rw [Bool.eq_iff_iff]; simp [Nat.beq_eq]
    rw [this]
    cases (x == y) <;> rfl

lemma pmF_eq (m : ℕ) : ∀ f e, pmF m f e = pm m f e
  | 0, _ => rfl
  | f+1, e => by
    show (bif Nat.beq e 0 then 1 else
      force (pmF m f (Nat.div e 256)) (fun h =>
        Nat.mod (Nat.mul (Nat.pow h 256) (Nat.pow 3 (Nat.mod e 256))) m)) = _
    rw [force_eq, pmF_eq m f, pm]

lemma rfold_eq {α β : Type} (z : β) (f : α → β → β) : ∀ l : List α, rfold z f l = l.foldr f z
  | [] => rfl
  | x :: xs => by
    show f x (rfold z f xs) = _
    rw [rfold_eq z f xs, List.foldr_cons]

lemma upF_eq (B : ℕ) : ∀ f v, upF B f v = up B f v
  | 0, _ => rfl
  | f+1, v => by
    show (bif Nat.blt B v then v else force (Nat.mul 2 v) (upF B f)) = _
    rw [force_eq, upF_eq B f, up]
    rfl

lemma foldr_pick {α β : Type} (p : α → Bool) (g : α → β) : ∀ l : List α,
    l.foldr (fun x acc => bif p x then g x :: acc else acc) [] = (l.filter p).map g
  | [] => rfl
  | x :: xs => by
    rw [List.foldr_cons, foldr_pick p g xs, List.filter_cons]
    cases p x <;> rfl

lemma prodsF_eq (B : ℕ) : ∀ rs, prodsF B rs = prods B rs
  | [] => rfl
  | r :: rs => by
    show rfold
      (rfold [] (fun x acc =>
        force (Nat.mul r x.1) (fun m => bif Nat.ble m B then (m, r :: x.2) :: acc else acc))
        (prodsF B rs))
      (fun x acc => x :: acc) (prodsF B rs) = _
    rw [prodsF_eq B rs, prods]
    have e : (fun (x : ℕ × List ℕ) (acc : List (ℕ × List ℕ)) =>
        force (Nat.mul r x.1) (fun m => bif Nat.ble m B then (m, r :: x.2) :: acc else acc)) =
        (fun x acc => bif Nat.ble (r*x.1) B then (r*x.1, r :: x.2) :: acc else acc) := by
      funext x acc; rw [force_eq]; rfl
    have cc : ∀ l t : List (ℕ × List ℕ), rfold t (fun x acc => x :: acc) l = l ++ t := by
      intro l t
      induction l with
      | nil => rfl
      | cons y l ih =>
        show y :: rfold t (fun x acc => x :: acc) l = _
        rw [ih, List.cons_append]
    rw [e, cc, rfold_eq]
    rw [foldr_pick (fun x : ℕ × List ℕ => Nat.ble (r*x.1) B)
      (fun x => (r*x.1, r :: x.2))]

lemma insertF_eq (c : Cand) : ∀ l, insertF c l = insertC c l
  | [] => rfl
  | d :: ds => by
    show (bif Nat.ble c.q d.q then c :: d :: ds
      else forceCF (insertF c ds) (fun t => d :: t)) = _
    rw [forceCF_eq, insertF_eq c ds, insertC]

lemma passF_eq (j q : ℕ) : passF j q = pass j q := by
  unfold passF pass
  rw [pmF_eq, force_eq]
  rfl

lemma genF_eq (j : ℕ) (x : ℕ × List ℕ) (e : ℕ) (acc : List Cand) :
    genF j x e acc = gen j x e acc := by
  unfold genF gen
  simp only [force_eq, forceCF_eq, upF_eq, passF_eq, insertF_eq]
  rfl

lemma candsF_eq (j : ℕ) (st : St) : candsF j st = cands j st := by
  unfold candsF cands
  rw [prodsF_eq, rfold_eq]
  have b : Nat.beq st.s3 0 = (st.s3 == 0) := by
    rw [Bool.eq_iff_iff]; simp [Nat.beq_eq]
  have f : (fun (x : ℕ × List ℕ) (acc : List Cand) =>
      genF j x 0 (bif Nat.beq st.s3 0 then acc else genF j x 1 acc)) =
      (fun x acc => gen j x 0 (bif st.s3 == 0 then acc else gen j x 1 acc)) := by
    funext x acc; rw [genF_eq, genF_eq, b]
  rw [f]
  rfl

lemma wminF_eq (p : Cand → Bool) : ∀ C m, wminF p C m = wmin p m C
  | [], _ => rfl
  | c :: cs, m => by
    show force (bif p c && Nat.blt c.q m then c.q else m) (wminF p cs) = _
    rw [force_eq, wminF_eq p cs, wmin]

lemma maxF_eq (a b : ℕ) : maxF a b = max a b := by
  unfold maxF
  by_cases h : a ≤ b
  · have : Nat.ble a b = true := by simpa [Nat.ble_eq] using h
    rw [this, cond_true, max_eq_right h]
  · have : Nat.ble a b = false := by
      rw [Bool.eq_false_iff]; simpa [Nat.ble_eq] using h
    rw [this, cond_false, max_eq_left (by omega)]

lemma repF_eq (b : ℕ) (t : List ℕ) : ∀ n, repF b n t = List.replicate n b ++ t
  | 0 => rfl
  | n+1 => by
    show b :: repF b n t = _
    rw [repF_eq b t n, List.replicate_succ]
    rfl

lemma rfold_map {α β : Type} (f : α → β) (t : List β) : ∀ l : List α,
    rfold t (fun x acc => f x :: acc) l = l.map f ++ t
  | [] => rfl
  | x :: xs => by
    show f x :: rfold t (fun x acc => f x :: acc) xs = _
    rw [rfold_map f t xs]; rfl

lemma rfold_filter {α : Type} (p : α → Bool) (t : List α) : ∀ l : List α,
    rfold t (fun x acc => bif p x then x :: acc else acc) l = l.filter p ++ t
  | [] => rfl
  | x :: xs => by
    show (bif p x then x :: rfold t (fun x acc => bif p x then x :: acc else acc) xs
      else rfold t (fun x acc => bif p x then x :: acc else acc) xs) = _
    rw [rfold_filter p t xs, List.filter_cons]
    cases p x <;> rfl

lemma rfold_filter_map (p : Cand → Bool) (t : List ℕ) : ∀ l : List Cand,
    rfold t (fun c acc => bif p c then c.q :: acc else acc) l = (l.filter p).map Cand.q ++ t
  | [] => rfl
  | x :: xs => by
    show (bif p x then x.q :: rfold t (fun c acc => bif p c then c.q :: acc else acc) xs
      else rfold t (fun c acc => bif p c then c.q :: acc else acc) xs) = _
    rw [rfold_filter_map p t xs, List.filter_cons]
    cases p x <;> rfl

lemma boundsF_eq (j : ℕ) (C : List Cand) (st : St) : boundsF j C st = bounds j C st := by
  unfold boundsF bounds
  rw [force_eq]
  have p : Nat.pow 2 (Nat.add j 1) = 2^(j+1) := rfl
  have a1 : Nat.add (2^(j+1)) 1 = 2^(j+1)+1 := rfl
  simp only [p, a1]
  rw [rfold_map (fun r => maxF (wminF (fun c => elemF r c.l) C (2^(j+1)+1))
    (Nat.sub (Nat.mul 2 r) 1))]
  rw [rfold_map (fun r => maxF (2^(j+1)+1) (Nat.sub (Nat.mul 2 r) 1))]
  rw [repF_eq]
  rw [rfold_filter_map (fun c => (List.rec (motive := fun _ => Bool) true (fun _ _ _ => false) c.l)
              && Nat.beq c.e 0)]
  have m : mersF (2^(j+1)) [] = mers (2^(j+1)) := by
    unfold mersF mers
    rw [rfold_filter (fun x => Nat.blt (2^(j+1)) x)]
    simp
  have f1 : (fun r => maxF (wminF (fun c => elemF r c.l) C (2^(j+1)+1))
      (Nat.sub (Nat.mul 2 r) 1)) =
      (fun r => max (wmin (fun c => c.l.contains r) (2^(j+1)+1) C) (2*r-1)) := by
    funext r
    rw [maxF_eq, wminF_eq]
    have : (fun c : Cand => elemF r c.l) = (fun c => c.l.contains r) := by
      funext c; exact elemF_eq r c.l
    rw [this]
    rfl
  have f2 : (fun r => maxF (2^(j+1)+1) (Nat.sub (Nat.mul 2 r) 1)) =
      (fun r => max (2^(j+1)+1) (2*r-1)) := by
    funext r; rw [maxF_eq]; rfl
  have f3 : wminF (fun c => Nat.beq c.e 1) C (2^(j+1)+1) =
      wmin (fun c => c.e == 1) (2^(j+1)+1) C := by
    rw [wminF_eq]
    have : (fun c : Cand => Nat.beq c.e 1) = (fun c => c.e == 1) := by
      funext c; rw [Bool.eq_iff_iff]; simp [Nat.beq_eq]
    rw [this]
  have f4 : (fun c : Cand => (List.rec (motive := fun _ => Bool) true (fun _ _ _ => false) c.l)
      && Nat.beq c.e 0) = (fun c => c.l.isEmpty && c.e == 0) := by
    funext c
    have a : (List.rec (motive := fun _ => Bool) true (fun _ _ _ => false) c.l) = c.l.isEmpty := by
      cases c.l <;> rfl
    have b : Nat.beq c.e 0 = (c.e == 0) := by
      rw [Bool.eq_iff_iff]; simp [Nat.beq_eq]
    rw [a, b]
  rw [m, f1, f2, f3, f4]
  simp only [List.append_assoc]

lemma mulUpF_eq : ∀ l, mulUpF l = mulUp l
  | [] => rfl
  | b :: bs => by
    show Nat.mul (Nat.add b 1) (mulUpF bs) = _
    rw [mulUpF_eq bs]; rfl

lemma mulDownF_eq : ∀ l, mulDownF l = mulDown l
  | [] => rfl
  | b :: bs => by
    show Nat.mul (Nat.sub b 1) (mulDownF bs) = _
    rw [mulDownF_eq bs]; rfl

lemma highF_eq (j : ℕ) (C : List Cand) (st : St) : highF LN LD j C st = high LN LD j C st := by
  unfold highF high
  rw [forceLF_eq, boundsF_eq, mulUpF_eq, mulDownF_eq]
  have a : (288230376151711745 : ℕ) = 2^58+1 := by norm_num
  have b : (288230376151711744 : ℕ) = 2^58 := by norm_num
  rw [a, b]
  rfl

lemma compatF_eq (c : Cand) (s : ℕ) (d : Cand) : compatF c s d = compat c s d := by
  unfold compatF compat
  have : ∀ l : List ℕ, rfold true (fun x a => bif elemF x c.l then false else a) l =
      l.all (fun x => !(c.l.contains x)) := by
    intro l
    induction l with
    | nil => rfl
    | cons x xs ih =>
      show (bif elemF x c.l then false
        else rfold true (fun x a => bif elemF x c.l then false else a) xs) = _
      rw [ih, elemF_eq, List.all_cons]
      cases c.l.contains x <;> rfl
  rw [this]

lemma filterF_eq (c : Cand) (s : ℕ) (cs : List Cand) :
    filterF c s cs = cs.filter (compat c s) := by
  unfold filterF
  rw [rfold_filter (compatF c s)]
  have : compatF c s = compat c s := funext (compatF_eq c s)
  rw [this, List.append_nil]

lemma inclF_eq (st : St) (c : Cand) : inclF st c = incl st c := by
  unfold inclF incl
  have : ∀ l : List ℕ, rfold [] (fun x acc => bif elemF x c.l then acc else x :: acc) l =
      l.filter (fun x => !(c.l.contains x)) := by
    intro l
    induction l with
    | nil => rfl
    | cons x xs ih =>
      show (bif elemF x c.l then rfold [] (fun x acc => bif elemF x c.l then acc else x :: acc) xs
        else x :: rfold [] (fun x acc => bif elemF x c.l then acc else x :: acc) xs) = _
      rw [ih, elemF_eq, List.filter_cons]
      cases c.l.contains x <;> rfl
  rw [this]
  rfl

lemma forceSF_eq {α : Type} (st : St) (k : St → α) : forceSF st k = k st := by
  unfold forceSF
  simp only [force_eq, forceLF_eq]

lemma nextSt_eq (st : St) : nextSt st = ⟨st.P, st.Q, st.free ++ st.new, [], st.s3⟩ := by
  unfold nextSt
  have : ∀ l t : List ℕ, rfold t (fun x a => x :: a) l = l ++ t := by
    intro l t
    have := rfold_map (fun x : ℕ => x) t l
    simpa using this
  rw [this]

lemma nodeF_eq (next : St → Bool) (j : ℕ) : ∀ f C st,
    nodeF TN TD LN LD next j f C st = node TN TD LN LD next j f C st := by
  intro f
  induction f with
  | zero => intro C st; rw [node.eq_def]; rfl
  | succ f ih =>
    intro C st
    rw [node.eq_def]
    show (bif lowF TN TD st then true
      else bif highF LN LD j C st then true
      else List.rec (motive := fun _ => Bool)
        (forceSF (nextSt st) next)
        (fun c cs _ =>
          bif nodeF TN TD LN LD next j f cs st then
            forceCF (filterF c (Nat.sub st.s3 c.e) cs) (fun C' =>
              forceSF (inclF st c) (nodeF TN TD LN LD next j f C'))
          else false) C) = _
    have l : lowF TN TD st = low TN TD st := rfl
    rw [l, highF_eq]
    cases C with
    | nil =>
      simp only [forceSF_eq, nextSt_eq]
    | cons c cs =>
      simp only [forceSF_eq, forceCF_eq, filterF_eq, inclF_eq, ih]
      rfl

lemma lenF_eq : ∀ l : List Cand, lenF l = l.length
  | [] => rfl
  | c :: cs => by
    show Nat.add (lenF cs) 1 = _
    rw [lenF_eq cs]; rfl

lemma goF_eq : ∀ n j st, goF TN TD LN LD n j st = go TN TD LN LD n j st := by
  intro n
  induction n with
  | zero => intro j st; rfl
  | succ n ih =>
    intro j st
    show forceCF (candsF j st) (fun C =>
      force (Nat.add j 1) (fun j' => nodeF TN TD LN LD (goF TN TD LN LD n j') j
        (Nat.add (lenF C) 1) C st)) = _
    rw [forceCF_eq, force_eq, candsF_eq, nodeF_eq, lenF_eq, go]
    have : goF TN TD LN LD n (Nat.add j 1) = go TN TD LN LD n (j+1) := by
      funext s; exact ih (j+1) s
    rw [this]

end

end OMA.P04

namespace OMA.P04

section
variable (TN TD LN LD : ℕ)

def nodeL (j : ℕ) : ℕ → List Cand → St → Option (List St)
  | 0, _, _ => none
  | f+1, C, st =>
    bif low TN TD st then some []
    else bif high LN LD j C st then some []
    else match C with
      | [] => some [⟨st.P, st.Q, st.free ++ st.new, [], st.s3⟩]
      | c :: cs =>
        match nodeL j f cs st, nodeL j f (cs.filter (compat c (st.s3 - c.e))) (incl st c) with
        | some a, some b => some (a ++ b)
        | _, _ => none

def step (j : ℕ) : List St → Option (List St)
  | [] => some []
  | s :: ss =>
    let C := cands j s
    match nodeL TN TD LN LD j (C.length+1) C s, step j ss with
    | some a, some b => some (a ++ b)
    | _, _ => none

def expand : ℕ → ℕ → List St → Option (List St)
  | 0, _, l => some l
  | k+1, j, l =>
    match step TN TD LN LD j l with
    | some m => expand k (j+1) m
    | none => none

lemma node_of_list (next : St → Bool) (j : ℕ) : ∀ f C st L,
    nodeL TN TD LN LD j f C st = some L → (∀ s ∈ L, next s = true) →
    node TN TD LN LD next j f C st = true := by
  intro f
  induction f with
  | zero => intro C st L h; simp [nodeL] at h
  | succ f ih =>
    intro C st L h all
    rw [node.eq_def]
    rw [nodeL.eq_def] at h
    simp only at h ⊢
    cases hl : low TN TD st
    swap
    · rfl
    rw [hl, cond_false] at h
    rw [cond_false]
    cases hh : high LN LD j C st
    swap
    · rfl
    rw [hh, cond_false] at h
    rw [cond_false]
    cases C with
    | nil =>
      simp only [Option.some.injEq] at h ⊢
      apply all
      rw [← h]; simp
    | cons c cs =>
      simp only at h ⊢
      cases h1 : nodeL TN TD LN LD j f cs st with
      | none => simp [h1] at h
      | some a =>
        cases h2 : nodeL TN TD LN LD j f (cs.filter (compat c (st.s3 - c.e))) (incl st c) with
        | none => simp [h1, h2] at h
        | some b =>
          simp only [h1, h2, Option.some.injEq] at h
          subst h
          rw [ih cs st a h1 (fun s hs => all s (List.mem_append_left _ hs)), cond_true]
          exact ih _ _ b h2 (fun s hs => all s (List.mem_append_right _ hs))

lemma go_of_step (n j : ℕ) : ∀ l m, step TN TD LN LD j l = some m →
    (∀ s ∈ m, go TN TD LN LD n (j+1) s = true) →
    ∀ s ∈ l, go TN TD LN LD (n+1) j s = true := by
  intro l
  induction l with
  | nil => intro m _ _ s hs; simp at hs
  | cons x xs ih =>
    intro m h all s hs
    rw [step.eq_def] at h
    simp only at h
    cases h1 : nodeL TN TD LN LD j ((cands j x).length+1) (cands j x) x with
    | none => simp [h1] at h
    | some a =>
      cases h2 : step TN TD LN LD j xs with
      | none => simp [h1, h2] at h
      | some b =>
        simp only [h1, h2, Option.some.injEq] at h
        subst h
        rcases List.mem_cons.mp hs with rfl | hs
        · rw [go]
          exact node_of_list TN TD LN LD _ j _ _ s a h1
            (fun t ht => all t (List.mem_append_left _ ht))
        · exact ih b h2 (fun t ht => all t (List.mem_append_right _ ht)) s hs

lemma go_of_expand (n : ℕ) : ∀ k j l m, expand TN TD LN LD k j l = some m →
    (∀ s ∈ m, go TN TD LN LD n (j+k) s = true) →
    ∀ s ∈ l, go TN TD LN LD (n+k) j s = true := by
  intro k
  induction k with
  | zero =>
    intro j l m h all s hs
    simp only [expand, Option.some.injEq] at h
    subst h
    simpa using all s hs
  | succ k ih =>
    intro j l m h all s hs
    rw [expand] at h
    cases h1 : step TN TD LN LD j l with
    | none => simp [h1] at h
    | some m1 =>
      simp only [h1] at h
      have := ih (j+1) m1 m h (fun t ht => by
        have := all t ht
        rwa [show j+1+k = j+(k+1) by omega])
      exact go_of_step TN TD LN LD (n+k) j l m1 h1 this s hs

end

end OMA.P04

namespace OMA.P04

section
variable (TN TD LN LD : ℕ)

noncomputable def nodeLF (j : ℕ) (f : ℕ) : List Cand → St → Option (List St) :=
  Nat.rec (motive := fun _ => List Cand → St → Option (List St)) (fun _ _ => none)
    (fun _ ih C st =>
      bif lowF TN TD st then some []
      else bif highF LN LD j C st then some []
      else List.rec (motive := fun _ => Option (List St))
        (forceSF (nextSt st) (fun s => some [s]))
        (fun c cs _ =>
          match ih cs st, forceCF (filterF c (Nat.sub st.s3 c.e) cs) (fun C' =>
              forceSF (inclF st c) (ih C')) with
          | some a, some b => some (a ++ b)
          | _, _ => none) C) f

noncomputable def stepF (j : ℕ) (l : List St) : Option (List St) :=
  List.rec (motive := fun _ => Option (List St)) (some [])
    (fun s _ ih =>
      match forceCF (candsF j s) (fun C => nodeLF TN TD LN LD j (Nat.add (lenF C) 1) C s), ih with
      | some a, some b => some (a ++ b)
      | _, _ => none) l

noncomputable def expandF (k : ℕ) : ℕ → List St → Option (List St) :=
  Nat.rec (motive := fun _ => ℕ → List St → Option (List St)) (fun _ l => some l)
    (fun _ ih j l =>
      match stepF TN TD LN LD j l with
      | some m => force (Nat.add j 1) (fun j' => ih j' m)
      | none => none) k

lemma nodeLF_eq (j : ℕ) : ∀ f C st,
    nodeLF TN TD LN LD j f C st = nodeL TN TD LN LD j f C st := by
  intro f
  induction f with
  | zero => intro C st; rw [nodeL.eq_def]; rfl
  | succ f ih =>
    intro C st
    rw [nodeL.eq_def]
    show (bif lowF TN TD st then some []
      else bif highF LN LD j C st then some []
      else List.rec (motive := fun _ => Option (List St))
        (forceSF (nextSt st) (fun s => some [s]))
        (fun c cs _ =>
          match nodeLF TN TD LN LD j f cs st,
            forceCF (filterF c (Nat.sub st.s3 c.e) cs) (fun C' =>
              forceSF (inclF st c) (nodeLF TN TD LN LD j f C')) with
          | some a, some b => some (a ++ b)
          | _, _ => none) C) = _
    have l : lowF TN TD st = low TN TD st := rfl
    rw [l, highF_eq]
    cases C with
    | nil => simp only [forceSF_eq, nextSt_eq]
    | cons c cs =>
      simp only [forceSF_eq, forceCF_eq, filterF_eq, inclF_eq, ih]
      rfl

lemma stepF_eq (j : ℕ) : ∀ l, stepF TN TD LN LD j l = step TN TD LN LD j l
  | [] => rfl
  | s :: l => by
    show (match forceCF (candsF j s) (fun C =>
        nodeLF TN TD LN LD j (Nat.add (lenF C) 1) C s), stepF TN TD LN LD j l with
      | some a, some b => some (a ++ b)
      | _, _ => none) = _
    rw [stepF_eq j l, forceCF_eq, candsF_eq, nodeLF_eq, lenF_eq]
    have a : Nat.add (cands j s).length 1 = (cands j s).length+1 := rfl
    rw [a]
    conv_rhs => rw [step.eq_def]

lemma expandF_eq : ∀ k j l, expandF TN TD LN LD k j l = expand TN TD LN LD k j l := by
  intro k
  induction k with
  | zero => intro j l; rfl
  | succ k ih =>
    intro j l
    show (match stepF TN TD LN LD j l with
      | some m => force (Nat.add j 1) (fun j' => expandF TN TD LN LD k j' m)
      | none => none) = _
    rw [stepF_eq, expand]
    cases step TN TD LN LD j l with
    | none => rfl
    | some m =>
      show force (Nat.add j 1) (fun j' => expandF TN TD LN LD k j' m) = _
      rw [force_eq]
      exact ih (j+1) m

end

end OMA.P04

namespace OMA.P04

deriving instance DecidableEq for St

/-- Every state in the list has been searched to the end. -/
def Good (n j : ℕ) (l : List St) : Prop := ∀ s ∈ l, go tn td ln ld n j s = true

lemma of_all {n j : ℕ} {l : List St} (h : l.all (goF tn td ln ld n j) = true) : Good n j l := by
  intro s hs
  rw [← goF_eq]
  exact List.all_eq_true.mp h s hs

lemma good_append {n j : ℕ} {a b : List St} (x : Good n j a) (y : Good n j b) :
    Good n j (a ++ b) :=
  fun s hs => (List.mem_append.mp hs).elim (x s) (y s)

lemma of_expand {n j : ℕ} (k : ℕ) {l m : List St}
    (h : expandF tn td ln ld k j l = some m) (g : Good n (j+k) m) : Good (n+k) j l := by
  rw [expandF_eq] at h
  exact go_of_expand tn td ln ld n k j l m h g

private def L3 : List St := [⟨1,1,[47,61,73,191],[],3⟩,
  ⟨488,487,[47,73,191,487],[],3⟩,
  ⟨384,383,[47,61,73,191,383],[],2⟩,
  ⟨187392,186521,[47,73,191,487,383],[],2⟩,
  ⟨282,281,[61,73,191,281],[],2⟩,
  ⟨137616,136847,[73,191,487,281],[],2⟩]

set_option maxRecDepth 100000 in
private theorem G3 : Good 58 9 L3 :=
  of_all (by decide +kernel)

private def L6 : List St := [⟨108288,107623,[61,73,191,383,281],[],1⟩,
  ⟨211378176,209972473,[73,191,383,281,1951],[],1⟩,
  ⟨165897216,164770813,[61,73,191,281,1531],[],1⟩,
  ⟨323831365632,321467856163,[73,191,281,1951,1531],[],1⟩,
  ⟨121715712,120860629,[61,73,191,383,1123],[],1⟩,
  ⟨237589069824,235799087179,[73,191,383,1951,1123],[],1⟩,
  ⟨186468470784,185037622999,[61,73,191,1531,1123],[],1⟩]

set_option maxRecDepth 100000 in
private theorem G6 : Good 56 11 L6 :=
  of_all (by decide +kernel)

private def L9 : List St := [⟨363986454970368,361008402471049,[73,191,1951,1531,1123],[],1⟩,
  ⟨2981777039117254656,2957019824640362359,[73,191,1951,1531,1123,8191],[],1⟩,
  ⟨2452540733590339584,2432113607447457113,[73,191,1951,1531,6737],[],0⟩,
  ⟨20091213689572061872128,19921442558602121212583,[73,191,1951,1531,8191,6737],[],0⟩,
  ⟨2236332779337940992,2217674616379654007,[73,191,1951,1531,1123,6143],[],0⟩,
  ⟨18320038128336412606464,18164972782765745971337,[73,191,1951,1531,1123,8191,6143],[],0⟩,
  ⟨1668513909584166912,1654501508524817567,[73,1951,1531,1123,4583],[],0⟩,
  ⟨13668465947313495343104,13552021856326780691297,[73,1951,1531,1123,8191,4583],[],0⟩,
  ⟨1114526525119266816,1105046719963880989,[73,191,1951,1123,3061],[],1⟩,
  ⟨9130201293777033756672,9051437683224149180899,[73,191,1951,1123,3061,8191],[],1⟩,
  ⟨7509679726253619806208,7444699752396666222893,[73,191,1951,3061,6737],[],0⟩,
  ⟨61519296317469653452455936,60979535671881093031716563,[73,191,1951,3061,8191,6737],[],0⟩,
  ⟨6847650970332775317504,6788302000738120915427,[73,191,1951,1123,3061,6143],[],0⟩,
  ⟨56095956748966095400992768,55602981688045948418262557,[73,191,1951,1123,3061,8191,6143],[],0⟩,
  ⟨6823131386780151447552,6763990972898915533669,[73,191,1951,1123,6121],[],1⟩]

set_option maxRecDepth 100000 in
private theorem G9 : Good 54 13 L9 :=
  of_all (by decide +kernel)

private def L12 : List St := [⟨55895092320503000658345984,55403850059015017136282779,[73,191,1951,1123,8191,6121],[],1⟩,
  ⟨915673402394480156785023909888,907570467816724995709448202799,[73,191,1951,1123,6121,16381],[],1⟩,
  ⟨872410600938410834275464118272,864687887871047372445965331853,[73,191,1123,8191,6121,15607],[],1⟩,
  ⟨14291830464573046287100653185531904,14164452291215627008037358101083993,[73,191,1123,6121,16381,15607],[],1⟩,
  ⟨684267720187597734059471536128,678198528572402824765237497739,[73,191,1951,1123,8191,12241],[],1⟩,
  ⟨11209673792113226079362262704848896,11109570096544530672479355450462559,[73,191,1951,1123,16381,12241],[],1⟩]

set_option maxRecDepth 100000 in
private theorem G12 : Good 53 14 L12 :=
  of_all (by decide +kernel)

private def L15 : List St := [⟨10680050576688025433200231735885824,10584644435429490886111061627212573,[73,191,1123,8191,15607,12241],[],1⟩,
  ⟨299383177765718728943468896020351418368,296698168169524059028579168472395633763,[191,1123,8191,15607,12241,28031],[],0⟩,
  ⟨287848723142895661475612645745594728448,285266752179260208871579221915006054923,[73,191,8191,15607,12241,26951],[],0⟩]

set_option maxRecDepth 100000 in
private theorem G15 : Good 52 15 L15 :=
  of_all (by decide +kernel)

private def L18 : List St := [⟨39090661109655071583968029399307964930588672,38739618091391801522340441159219841815142339,[191,1123,8191,15607,24481,149503],[],1⟩,
  ⟨10246131364773910123017028121911409303886457995264,10154080037552796488822175372684271958008773617629,[191,1123,15607,24481,262111,149503],[],1⟩,
  ⟨37584599679916648449311726896766134089940992,37247071452151005171975024136972085657371459,[73,191,8191,15607,24481,143743],[],1⟩,
  ⟨9851374591302312558345995360365164938582613295104,9762867145394752116631545551565890343739290489949,[73,191,15607,24481,262111,143743],[],1⟩,
  ⟨5619047990546258609765900417974124110982538067968,5568548923310931726225782033549737722034005234877,[191,8191,15607,24481,149503,143743],[],1⟩,
  ⟨1472819906898060936722959690356033618977855018071228416,1459577926837951625692765954595755304060055146118845347,[191,15607,24481,262111,149503,143743],[],1⟩,
  ⟨1104614930173545702542219767767025214233391263553421312,1094682052991232891536642909501308090610610851087825291,[191,15607,24481,196583,149503,143743],[],0⟩,
  ⟨34271264534492117553067861391174106240516096,33963468845821253201171106688027022110275523,[73,191,1123,8191,15607,24481,131071],[],1⟩,
  ⟨8982909689664797916069723284963427334914154954752,8902198782647054497812159945105450792346427609053,[73,191,1123,15607,24481,131071,262111],[],1⟩,
  ⟨7645507862470777520678803062034249012984254824448,7576808374407725912889658677711884281515035599501,[1123,8191,15607,24481,131071,223087],[],1⟩,
  ⟨2003979356847940437500162428195921077291329000545714176,1985964819824383446753421325673739700912187496020806611,[1123,15607,24481,131071,262111,223087],[],1⟩,
  ⟨6737182267248598437052292463722570501185616216064,6676640596118079418045819666052416087504293137909,[73,191,1123,15607,24481,131071,196583],[],0⟩,
  ⟨1502984517635955328125121821146940807968496750409285632,1489471720666193983133587771840635347713070243256705083,[1123,15607,24481,131071,223087,196583],[],0⟩,
  ⟨5123691132964709542653857549426093579382118416384,5077640482856814817334683963180103886552521515069,[191,1123,8191,15607,24481,131071,149503],[],1⟩,
  ⟨1342980930243645947644087909995172240279005822355243008,1330905424602082588586411348273100209808167966836250659,[191,1123,15607,24481,131071,262111,149503],[],1⟩,
  ⟨1007235697682734460733065932496379180209254366766432256,998177799041441227236104177533834362330154336996809227,[191,1123,15607,24481,131071,196583,149503],[],0⟩,
  ⟨4926288649246034945548186667812930727436745703424,4882010902304884398895938388657068239197334502589,[73,191,8191,15607,24481,131071,143743],[],1⟩,
  ⟨1291239370431176711647526303873782898829900289815871488,1279628759614035554679013306989292813244252543808105379,[73,191,15607,24481,131071,262111,143743],[],1⟩,
  ⟨1098995882182999443932453867349051090122408725485453312,1089113166162489745896498207310339382277815762179072243,[8191,15607,24481,131071,223087,143743],[],1⟩,
  ⟨288060008670750350248023348078594479334164795854443138514944,285468541096016349786677041616320365828220567240518804684973,[15607,24481,131071,262111,223087,143743],[],1⟩,
  ⟨968429527823382533735644727905337174122425217361903616,959720349207801089788160256257372445666129608522453387,[73,191,15607,24481,131071,196583,143743],[],0⟩,
  ⟨216045006503062762686017511058945859500623596890832353886208,214101133543720721717571307087688446786319855976448558745669,[15607,24481,131071,223087,196583,143743],[],0⟩,
  ⟨736499858216879208499236099584704395474703229644701696,729875275927287132288139476919397672964719100140563267,[191,8191,15607,24481,131071,149503,143743],[],1⟩,
  ⟨193045450836942643098151772534346038506665412928632050941952,191308338448577157531176526434820243458455488056943178476637,[191,15607,24481,131071,262111,149503,143743],[],1⟩,
  ⟨144784088127706982323613829400759528879999059696474038206464,143481071367613886326599322791245952744423374862932348716661,[191,15607,24481,131071,196583,149503,143743],[],0⟩,
  ⟨9588591102667960623978459266182989685456896,9502287813819313014626772156744351746808323,[73,1123,8191,15607,24481,36671],[],0⟩,
  ⟨2513284791102504495072241915177755792434477924352,2490654161167993953576837876776418780707676349853,[73,1123,15607,24481,36671,262111],[],0⟩,
  ⟨1433532724213270785127275574131421689934547779584,1420620535029428753625746317749750819203084713469,[1123,8191,15607,24481,36671,149503],[],0⟩,
  ⟨375746129408988832031280455286735201992124187602321408,372360269057098600041597993091704936972139737332073059,[1123,15607,24481,36671,262111,149503],[],0⟩,
  ⟨1406492897303747136167656319000785659021559332864,1393824083394458290924498820267731747277085242609,[73,1123,8191,15607,24481,146683],[],0⟩,
  ⟨368658666298079769355176733085933930657458959855648768,365336624322604857092511310279195436010544090025487599,[73,1123,15607,24481,262111,146683],[],0⟩,
  ⟨210276314118499411845609290315893459166359206500499456,208380881939721697868085347126486699413166075025773327,[1123,8191,15607,24481,149503,146683],[],0⟩,
  ⟨55115945246228117837676342303279466369012744334258913411072,54618921346102393949901718420670555269884373091080472513297,[1123,15607,24481,262111,149503,146683],[],0⟩,
  ⟨1378302439461903331933159648758207669346316058624,1365887357221829510661496110126903353141468772989,[73,8191,15607,24481,36671,143743],[],0⟩,
  ⟨361269609012238406139664341855311328627701594758053888,358014101088770954868995406921472764795263521556919779,[73,15607,24481,36671,262111,143743],[],0⟩,
  ⟨206061727909312395737335100127947079397951636028522496,204204257566735177332425652952302432004709005968174467,[8191,15607,24481,36671,149503,143743],[],0⟩,
  ⟨54011251625765690671504377764736464875155899222708088471552,53524182155074524065779420320980942755186282263324177719837,[15607,24481,36671,262111,149503,143743],[],0⟩,
  ⟨202174915030029828341283589918448933770395024743202816,200352455219369618112360233921744564548850064028345487,[73,8191,15607,24481,146683,143743],[],0⟩,
  ⟨52992471328351178366190524320704486928425780725490376507392,52514582390004189973048853273462389558463639132533663943057,[73,15607,24481,262111,146683,143743],[],0⟩,
  ⟨30225958496649579456335261827167789394409137779207793803264,29953293112661416016652192052002577633746731122429735342961,[8191,15607,24481,149503,146683,143743],[],0⟩,
  ⟨7922586433473814570458948148042603613747367921583713249361133568,7851087611052796413540722710942447626158989441231180360478850671,[15607,24481,262111,149503,146683,143743],[],0⟩,
  ⟨1256795813008894934906104612937136824052206272512,1245474366045111176140145653356638927805913703933,[73,1123,8191,15607,24481,36671,131071],[],0⟩,
  ⟨329421264139387469178108892306178807225971890500665344,326452531558450135489269717346961986006135846851582563,[73,1123,15607,24481,36671,131071,262111],[],0⟩,
  ⟨187896001228081828348202264052553703743101046565634048,186202154146842256166480195613777589623767516479095299,[1123,8191,15607,24481,36671,131071,149503],[],0⟩,
  ⟨49249796673894984192003991835342956395511701517411471589376,48805632825582970606052290552522857793875327511852147916189,[1123,15607,24481,36671,131071,262111,149503],[],0⟩,
  ⟨184351837035396744631767049044070977899273824877150208,182689916434595042649764984871311867847354839834004239,[73,1123,8191,15607,24481,131071,146683],[],0⟩,
  ⟨48320828709021911528921724759039532159134460786199595319296,47885036686588141223972549949604424993338024423730685088529,[73,1123,15607,24481,131071,262111,146683],[],0⟩,
  ⟨27561337044139954909427700900284787479853033914433464696832,27312690576721262661267814533215738178783090619703135743217,[1123,8191,15607,24481,131071,149503,146683],[],0⟩,
  ⟨7224157175313611861219913538375446215919238425379984298616029184,7158956639754986877407568135115710349779014665421008612790351087,[1123,15607,24481,131071,262111,149503,146683],[],0⟩,
  ⟨180656857345150593523143101482035795636560338435964928,179028221798422415791912956650443349399605453544441219,[73,8191,15607,24481,36671,131071,143743],[],0⟩,
  ⟨47352330192452112369538084615659366465890103428127639207936,46925266243806297825634096980604356754479985033987032353309,[73,15607,24481,36671,131071,262111,143743],[],0⟩,
  ⟨27008922800529394334083986243970279590848316837530500595712,26765256243529546428138362758111232065289214121254595564157,[8191,15607,24481,36671,131071,149503,143743],[],0⟩,
  ⟨7079362773092360607695421802379537924116434022918794572143263744,7015468079247772943825774400891293147865021202536163297916755427,[15607,24481,36671,131071,262111,149503,143743],[],0⟩,
  ⟨26499470462816069660348722697790938647153216683141079498752,26260396658057995215605168220356981819982326742259271326577,[73,8191,15607,24481,131071,146683,143743],[],0⟩,
  ⟨6945829201949645650813324403763378510682623931251474629576884224,6883138828440239183957486247405988861817387644740319866680424047,[73,15607,24481,131071,262111,146683,143743],[],0⟩]

set_option maxRecDepth 100000 in
private theorem G18 : Good 49 18 L18 :=
  of_all (by decide +kernel)

private def L19 : List St := [⟨3961776832072853678500775438210536491503994506996323949381419008,3926008081569644458718619464448029853032817794947987841137241231,[8191,15607,24481,131071,149503,146683,143743],[],0⟩,
  ⟨1038429249008279823379195251660240140861095008217820463020262499024896,1029049904268301078719196066445937552808284905051612041028323436298641,[15607,24481,131071,262111,149503,146683,143743],[],0⟩]

set_option maxRecDepth 100000 in
private theorem G19 : Good 49 18 L19 :=
  of_all (by decide +kernel)

private def L17 : List St := L18 ++ (L19)

private theorem G17 : Good 49 18 L17 :=
  good_append G18 (G19)

private def L16 : List St := [⟨261468998218476238655608073357956743168,259122680423749366382884899695790999613,[73,191,1123,8191,15607,24481],[],1⟩]

set_option maxRecDepth 100000 in
private theorem G16 : Good 52 15 L16 :=
  of_expand 3 (m := L17) (by decide +kernel) G17

private def L20 : List St := [⟨7329498958060325921994005512370243424485376,7263467854958118489078646623372717510152003,[191,1123,8191,15607,28031,24481],[],0⟩,
  ⟨7047112439984371584245948793143650141863936,6983615360100469173385130931701263230569963,[73,191,8191,15607,26951,24481],[],0⟩]

set_option maxRecDepth 100000 in
private theorem G20 : Good 52 15 L20 :=
  of_all (by decide +kernel)

private def L14 : List St := L15 ++ (L16 ++ (L20))

private theorem G14 : Good 52 15 L14 :=
  good_append G15 (good_append G16 (G20))

private def L13 : List St := [⟨10680050576688025433200231735885824,10584644435429490886111061627212573,[73,191,1123,8191,15607,12241],[],1⟩]

set_option maxRecDepth 100000 in
private theorem G13 : Good 53 14 L13 :=
  of_expand 1 (m := L14) (by decide +kernel) G14

private def L23 : List St := [⟨174960588547303232646686196297281568768,173387060496770490205385300515369158313,[73,191,1123,16381,15607,12241],[],1⟩]

set_option maxRecDepth 100000 in
private theorem G23 : Good 51 16 L23 :=
  of_all (by decide +kernel)

private def L24 : List St := [⟨6416154703206704147619276190613909689860096,6358276895477070646321684355199102404496023,[73,1123,16381,15607,12241,36671],[],0⟩,
  ⟨4904495218158004217551907454605396935704576,4860212692784973610947155358746312876671703,[191,1123,16381,15607,12241,28031],[],0⟩,
  ⟨4715537782526916726293486362604332841435136,4672954667448461481525339234189714185693663,[73,191,16381,15607,12241,26951],[],0⟩]

set_option maxRecDepth 100000 in
private theorem G24 : Good 51 16 L24 :=
  of_all (by decide +kernel)

private def L22 : List St := L23 ++ (L24)

private theorem G22 : Good 51 16 L22 :=
  good_append G23 (G24)

private def L21 : List St := [⟨174960588547303232646686196297281568768,173387060496770490205385300515369158313,[73,191,1123,16381,15607,12241],[],1⟩]

set_option maxRecDepth 100000 in
private theorem G21 : Good 53 14 L21 :=
  of_expand 2 (m := L22) (by decide +kernel) G22

private def L25 : List St := [⟨522283742642780038151584874496,517638171101377305104290004197,[191,1951,1123,8191,6121,9343],[],1⟩,
  ⟨8556052271974022584999263413993472,8479430880811661634913374558751057,[191,1951,1123,6121,16381,9343],[],1⟩,
  ⟨8151804655168510835469936721133568,8078778936379195600762654095502579,[191,1123,8191,6121,15607,9343],[],1⟩,
  ⟨133542863860970544506668503365610110976,132338477756827603136093036738427746599,[191,1123,6121,16381,15607,9343],[],1⟩]

set_option maxRecDepth 100000 in
private theorem G25 : Good 53 14 L25 :=
  of_all (by decide +kernel)

private def L30 : List St := [⟨6393797577432913227051702033580032,6336408852451959591781613941375477,[191,1951,1123,8191,12241,9343],[],1⟩,
  ⟨838047836069286802496120688945401954304,830519444699730795654407920910025145867,[191,1951,1123,8191,12241,9343,131071],[],1⟩,
  ⟨626131809162850326498719076744425373696,620505509694063046944398108437076336179,[191,1951,1123,8191,9343,97927],[],1⟩,
  ⟨82068348490593117994840106827045322581082112,81330277661110537626049204470956032459317709,[191,1951,1123,8191,9343,131071,97927],[],1⟩,
  ⟨234473344759619793862440016975446933504,232362449028265810190223564844180117067,[1951,1123,8191,12241,9343,36671],[],0⟩]

set_option maxRecDepth 100000 in
private theorem G30 : Good 50 17 L30 :=
  of_all (by decide +kernel)

private def L33 : List St := [⟨30732890244332885621137737905005780468236288,30455978556583828007442792867691532124088757,[1951,1123,8191,12241,9343,36671,131071],[],0⟩,
  ⟨8055459327722581315927654757756875130090349920256,7982846995444743742858837881343495176577028186027,[1951,1123,12241,9343,36671,131071,262111],[],0⟩,
  ⟨7674863214936762860395485011541283544771711729664,7605680157000009616814666334470003242752313019339,[1123,8191,12241,9343,36671,131071,249727],[],0⟩,
  ⟨2011673746993504786863981367345108912487202904885690368,1993532431631429520672909007594267019961051517811964629,[1123,12241,9343,36671,131071,262111,249727],[],0⟩,
  ⟨4508023272599724994450967946857867902202771668992,4467374302615385643615731186211597006557711143031,[1951,1123,8191,12241,9343,131071,146683],[],0⟩,
  ⟨1181606996027659117745532110486809471582172887702831104,1170947945832821346433762916949107902985848225410998441,[1951,1123,12241,9343,131071,262111,146683],[],0⟩,
  ⟨1125779635819784123414251323432921635481293763354034176,1115623982469232410623225701939063485656637530615702537,[1123,8191,12241,9343,131071,249727,146683],[],0⟩,
  ⟨295080351903995256156356242887649955719272870900252605939712,292417317668992976380864311960949869288946919787212407675607,[1123,12241,9343,131071,262111,249727,146683],[],0⟩,
  ⟨4417668575281386310724822997417150907626156982272,4377833725659029189273849375180583902112890197451,[1951,8191,12241,9343,36671,131071,143743],[],0⟩,
  ⟨1157923945604154728676704805499004258699707258937278464,1147478375666213799829757933577958027166711762544079061,[1951,12241,9343,36671,131071,262111,143743],[],0⟩,
  ⟨1103215537967870040604688597498990261859664930868822016,1093263282807652382349790582915721676122945730338845877,[8191,12241,9343,36671,131071,249727,143743],[],0⟩]

set_option maxRecDepth 100000 in
private theorem G33 : Good 49 18 L33 :=
  of_all (by decide +kernel)

private def L34 : List St := [⟨289166031087834352082976137667655335516560494359888676257792,286556332319996573590085959478622724250261428324845231666347,[12241,9343,36671,131071,262111,249727,143743],[],0⟩]

set_option maxRecDepth 100000 in
private theorem G34 : Good 49 18 L34 :=
  of_all (by decide +kernel)

private def L35 : List St := [⟨648001297296574869602359936553137363734235210787586048,642153784380843378570256047899613588513625072832705033,[1951,8191,12241,9343,131071,146683,143743],[],0⟩]

set_option maxRecDepth 100000 in
private theorem G35 : Good 49 18 L35 :=
  of_all (by decide +kernel)

private def L36 : List St := [⟨169848916036999832221213767689815940683107859569955754213376,168315570577847238800428382971015617298894781465253148904663,[1951,12241,9343,131071,262111,146683,143743],[],0⟩]

set_option maxRecDepth 100000 in
private theorem G36 : Good 49 18 L36 :=
  of_all (by decide +kernel)

private def L37 : List St := [⟨161824067971279049036058142235541887570623090719562288594944,160363138112074874400214332073826802618742048563292929775991,[8191,12241,9343,131071,249727,146683,143743],[],0⟩,
  ⟨42416030104087894100939271777642355234911159554685910588197961728,42032942493694057403914578794202817061201097090973273116514777001,[12241,9343,131071,262111,249727,146683,143743],[],0⟩]

set_option maxRecDepth 100000 in
private theorem G37 : Good 49 18 L37 :=
  of_all (by decide +kernel)

private def L32 : List St := L33 ++ (L34 ++ (L35 ++ (L36 ++ (L37))))

private theorem G32 : Good 49 18 L32 :=
  good_append G33 (good_append G34 (good_append G35 (good_append G36 (G37))))

private def L31 : List St := [⟨30732890244332885621137737905005780468236288,30455978556583828007442792867691532124088757,[1951,1123,8191,12241,9343,36671,131071],[],0⟩]

set_option maxRecDepth 100000 in
private theorem G31 : Good 50 17 L31 :=
  of_expand 1 (m := L32) (by decide +kernel) G32

private def L38 : List St := [⟨22961505705620047173361025982371567304179712,22754557545990985994498023034496026324020109,[1951,1123,8191,9343,36671,97927],[],0⟩,
  ⟨3009610475847030823106776397561406069693443211264,2982462612110584525284850377154428666315639706739,[1951,1123,8191,9343,36671,131071,97927],[],0⟩]

set_option maxRecDepth 100000 in
private theorem G38 : Good 50 17 L38 :=
  of_all (by decide +kernel)

private def L29 : List St := L30 ++ (L31 ++ (L38))

private theorem G29 : Good 50 17 L29 :=
  good_append G30 (good_append G31 (G38))

private def L28 : List St := [⟨6393797577432913227051702033580032,6336408852451959591781613941375477,[191,1951,1123,8191,12241,9343],[],1⟩]

set_option maxRecDepth 100000 in
private theorem G28 : Good 52 15 L28 :=
  of_expand 2 (m := L29) (by decide +kernel) G29

private def L39 : List St := [⟨172325632306971877295497473209049022464,170772554982432762958106277334010480627,[191,1951,8191,12241,9343,26951],[],0⟩]

set_option maxRecDepth 100000 in
private theorem G39 : Good 52 15 L39 :=
  of_all (by decide +kernel)

private def L42 : List St := [⟨156532952290712581624679769186106343424,155121625116876422766405690898813052437,[191,1951,1123,8191,9343,24481],[],1⟩,
  ⟨41029165190823256194808063660908705887551488,40659084281009596047725362047178787987314507,[191,1951,1123,9343,24481,262111],[],1⟩,
  ⟨39090661109655071583968029399307964930588672,38738058075562198428186193971087887145934699,[191,1123,8191,9343,24481,249727],[],1⟩,
  ⟨10246131364773910123017028121911409303886457995264,10153671140243683392210311487955817187708089889589,[191,1123,9343,24481,262111,249727],[],1⟩,
  ⟨30771873893117442146106047745681529415663616,30494274430350917816688329933961366287222771,[191,1951,1123,9343,24481,196583],[],0⟩,
  ⟨7684598523580432592262771091433556977914843496448,7615243670668243653608126569418370118809280933517,[191,1123,9343,24481,249727,196583],[],0⟩,
  ⟨22500672694076189333057968741887670229139456,22297647759175167637711453226868084596451691,[191,1951,8191,9343,24481,143743],[],1⟩,
  ⟨5897696321189698138466490302873661019100201091072,5844458751805162364688186716747620521660549179701,[191,1951,9343,24481,262111,143743],[],1⟩,
  ⟨5619047990546258609765900417974124110982538067968,5568324681955537088662768079986086162018091438357,[191,8191,9343,24481,249727,143743],[],1⟩,
  ⟨1472819906898060936722959690356033618977855018071228416,1459519150712047781846486804213233030012723964999191627,[191,9343,24481,262111,249727,143743],[],1⟩,
  ⟨4423272240892273603849867727155245764325150818304,4383338489441931979724230609697408674224262771853,[191,1951,9343,24481,196583,143743],[],0⟩,
  ⟨1104614930173545702542219767767025214233391263553421312,1094637970952865347500592937467904775988002469226534131,[191,9343,24481,249727,196583,143743],[],0⟩,
  ⟨20517087122648279498710026706761330645270528,20331946525694109608415560311798325595970027,[191,1951,1123,8191,9343,24481,131071],[],1⟩,
  ⟨5377774739891585835965882520162625898093148635136,5329226835796208763571410928885770920285299746997,[191,1951,1123,9343,24481,131071,262111],[],1⟩]

set_option maxRecDepth 100000 in
private theorem G42 : Good 49 18 L42 :=
  of_all (by decide +kernel)

private def L43 : List St := [⟨5123691132964709542653857549426093579382118416384,5077436010022012910180792629984460456104806932629,[191,1123,8191,9343,24481,131071,249727],[],1⟩]

set_option maxRecDepth 100000 in
private theorem G43 : Good 49 18 L43 :=
  of_all (by decide +kernel)

private def L46 : List St := [⟨1342980930243645947644087909995172240279005822355243008,1330851830022879825900397737037856914610087049918319819,[191,1123,9343,24481,131071,262111,249727],[],1⟩]

set_option maxRecDepth 100000 in
private theorem G46 : Good 48 19 L46 :=
  of_all (by decide +kernel)

private def L49 : List St := [⟨704108785955580646598423562155548863511399404590985646178304,697748313407205595281841828358366888190178709140526142944053,[191,1123,9343,24481,131071,262111,249727,524287],[],1⟩,
  ⟨158031448948555528012359234239991764158843710976524318930306840133632,156603892292315550625567254244935707954370669132427104453103555223771,[1123,9343,131071,262111,249727,524287,224441807],[],0⟩,
  ⟨154651039565793648261975721080248465798298206708668707026660310908928,153254019385607078335553418391191069124974937714132457813456587428043,[9343,24481,131071,262111,249727,524287,219640831],[],1⟩,
  ⟨141207856652112443878408251188264892232684083804503405396713965355008,139932273666846273651746758920095516479541714513441145239820114406603,[191,1123,9343,131071,262111,249727,524287,200548351],[],1⟩,
  ⟨31015011120006711731006895126655489566377069759978853308167545416593132486656,30734840871905532694123062730766441838940736674896973810065784218781354807093,[9343,131071,262111,249727,524287,219640831,200548351],[],1⟩,
  ⟨105905892489084332908806188391198669174513062853377554047535474016256,104949205075697626887008670369611180270064563837536181644733550068939,[191,1123,9343,131071,262111,249727,524287,150411263],[],0⟩]

set_option maxRecDepth 100000 in
private theorem G49 : Good 39 28 L49 :=
  of_all (by decide +kernel)

private def L50 : List St := [⟨90027507092648595524139274704086400531512954424470053101142693380096,89214254950119197219584044024628514239812316160559810974156493103819,[191,1123,9343,24481,131071,262111,524287,127860223],[],1⟩,
  ⟨77730365436210420068846435726198181762495433738388460076227171975168,77028197878179003908526683841776800743208060955443657496030622059723,[191,9343,24481,131071,262111,249727,524287,110395391],[],0⟩,
  ⟨70868988670311628362454808947258778174913181185311170062889512861696,70228802441634495854203240611728694558912829556329750835105988595019,[191,1123,9343,24481,131071,249727,524287,100650623],[],0⟩]

set_option maxRecDepth 100000 in
private theorem G50 : Good 39 28 L50 :=
  of_all (by decide +kernel)

private def L48 : List St := L49 ++ (L50)

private theorem G48 : Good 39 28 L48 :=
  good_append G49 (G50)

private def L47 : List St := [⟨704108785955580646598423562155548863511399404590985646178304,697748313407205595281841828358366888190178709140526142944053,[191,1123,9343,24481,131071,262111,249727,524287],[],1⟩]

set_option maxRecDepth 100000 in
private theorem G47 : Good 48 19 L47 :=
  of_expand 9 (m := L48) (by decide +kernel) G48

private def L51 : List St := [⟨704020149214184565965879052353489182143540990206710200139776,697660477186424085213332402107722389633814443395231533835999,[191,1123,9343,24481,131071,249727,524221],[],1⟩]

set_option maxRecDepth 100000 in
private theorem G51 : Good 48 19 L51 :=
  of_all (by decide +kernel)

private def L45 : List St := L46 ++ (L47 ++ (L51))

private theorem G45 : Good 48 19 L45 :=
  good_append G46 (good_append G47 (G51))

private def L44 : List St := [⟨1342980930243645947644087909995172240279005822355243008,1330851830022879825900397737037856914610087049918319819,[191,1123,9343,24481,131071,262111,249727],[],1⟩]

set_option maxRecDepth 100000 in
private theorem G44 : Good 49 18 L44 :=
  of_expand 1 (m := L45) (by decide +kernel) G45

private def L52 : List St := [⟨4033331054918689376974411890121969423569861476352,3996915043860525149151156092774250240632575817741,[191,1951,1123,9343,24481,131071,196583],[],0⟩,
  ⟨1007235697682734460733065932496379180209254366766432256,998137603158157363922070757580235189842451261237006707,[191,1123,9343,24481,131071,249727,196583],[],0⟩]

set_option maxRecDepth 100000 in
private theorem G52 : Good 49 18 L52 :=
  of_all (by decide +kernel)

private def L57 : List St := [⟨2949208171357954288262574078936700712273766776832,2922574989442848397442477885898826716141519591061,[191,1951,8191,9343,24481,131071,143743],[],1⟩,
  ⟨3092091408843904457620319267913025988382006229635956736,3064164979956386073753373612036967174058427790689132267,[191,1951,9343,24481,131071,143743,1048447],[],1⟩,
  ⟨2645227386719747223862774043472537096458285087610372096,2621336417556005684572889362765576950028664742251569547,[191,1951,8191,24481,131071,143743,896927],[],0⟩,
  ⟨2773383363151545537364477720330694573707496083534919403307008,2748332302977341491973392133723480856526703463019431336843509,[191,1951,24481,131071,143743,1048447,896927],[],0⟩,
  ⟨2319351680617378706826912658046347414554882953837543424,2298403571522528708049085326285300193201891393517693291,[191,1951,8191,9343,24481,131071,143743,786431],[],0⟩,
  ⟨2431719630839929470415262922503376854095237923185064727805952,2409754329352080656367939363087844131661943425859444977869077,[191,1951,9343,24481,131071,143743,1048447,786431],[],0⟩,
  ⟨2209499574650637625497708298754113186424109688934105088,2189543498315761490941147909991340695679052071789853163,[191,8191,9343,24481,131071,143743,749183],[],0⟩]

set_option maxRecDepth 100000 in
private theorem G57 : Good 47 20 L57 :=
  of_all (by decide +kernel)

private def L58 : List St := [⟨2316545410043311717177821270412152462079984955143584611303424,2295620312178665187892773702786691178362615107511856179187861,[191,9343,24481,131071,143743,1048447,749183],[],0⟩]

set_option maxRecDepth 100000 in
private theorem G58 : Good 47 20 L58 :=
  of_all (by decide +kernel)

private def L56 : List St := L57 ++ (L58)

private theorem G56 : Good 47 20 L56 :=
  good_append G57 (G58)

private def L55 : List St := [⟨2949208171357954288262574078936700712273766776832,2922574989442848397442477885898826716141519591061,[191,1951,8191,9343,24481,131071,143743],[],1⟩]

set_option maxRecDepth 100000 in
private theorem G55 : Good 48 19 L55 :=
  of_expand 1 (m := L56) (by decide +kernel) G56

private def L61 : List St := [⟨1546234453744919137884608438697564943036588635891695616,1532268073490022657749924403364238162525688881838598507,[191,1951,8191,9343,24481,131071,143743,524287],[],1⟩,
  ⟨6485327874777609482293552405392913108759958691038733954711552,6426747544865070822743433177222926562174783632118060398553397,[191,1951,8191,9343,24481,143743,524287,4194271],[],1⟩,
  ⟨6178208602636978663450359938865047969514259309823381804679168,6122402331036188562370512192529108121381281203651750608699029,[191,8191,9343,24481,131071,143743,524287,3995647],[],1⟩,
  ⟨25913087352199405772707268081503382477190511423931535248675303325696,25679014547397485637682330544271254849373987695321631677298685062859,[191,8191,9343,24481,143743,524287,4194271,3995647],[],1⟩,
  ⟨5547443904514091330018264310816518116911685488052267061870592,5497335022208962679458639031118314262313201783950040088147477,[191,1951,8191,24481,131071,143743,524287,3587711],[],0⟩,
  ⟨23267488640274126870938365487457019075255408915343958274126091649024,23057312860935408106535665387687643079306655159569918590554406504267,[191,1951,8191,24481,143743,524287,4194271,3587711],[],0⟩,
  ⟨22165633142183919994604817756985398980801942296965064781229107183616,21965410189484175103290872668770799027268957768434625828086202032619,[191,8191,24481,131071,143743,524287,3995647,3587711],[],0⟩,
  ⟨92968694450534034483611138183226663354006124121776256190095369845239447552,92128882960857980594654911799317968006902398768370066506592942685554925749,[191,8191,24481,143743,524287,4194271,3995647,3587711],[],0⟩,
  ⟨4864023738303374520264646226996581387738943676874496516554752,4820087856407107564959749944075354636858472555066197934038547,[191,1951,8191,9343,24481,131071,143743,3145721],[],0⟩,
  ⟨20401038572901171255859438259797405410314594773491748253483132780544,20216754713580495453591295357686881768091022542010057074997790564237,[191,1951,8191,9343,24481,143743,4194271,3145721],[],0⟩,
  ⟨19434926721904401795146393167606436428756334824616228257378961719296,19259369583189490120608729984794858528699645289232588576547318204909,[191,8191,9343,24481,131071,143743,3995647,3145721],[],0⟩,
  ⟨81515368971735419126132252763882983332912689977512756925533372528315072512,80779015321053765917655698522055516076027589946914858521543696874621876339,[191,8191,9343,24481,143743,4194271,3995647,3145721],[],0⟩]

set_option maxRecDepth 100000 in
private theorem G61 : Good 45 22 L61 :=
  of_all (by decide +kernel)

private def L64 : List St := [⟨1778083032677247293095578166429632620855266882311840023445504,1762020945233337125120921318177882125329278249848123482935101,[191,1951,8191,9343,24481,131071,524287,1149943],[],1⟩,
  ⟨816444302887920865643278583712757821662078176328826715729017345933312,809069055119349424045857196899997813066493673615437946088301447273777,[191,1951,24481,131071,524287,1149943,459171077],[],0⟩,
  ⟨777869776551988088814570390342371143969095115134924147179740125462528,770842986872115834385126125892538930904172414405133322986433977124731,[191,8191,24481,131071,524287,1149943,437476631],[],0⟩,
  ⟨715945332252793282416631375417646214906226745952753204366414811496448,709477929182528114330359857186590555508749798851232653545525023446211,[191,1951,8191,9343,24481,524287,1149943,402650111],[],0⟩,
  ⟨682041015681674668047625028115669957336490119146451740735998191992832,675879882952829584428918141100021244219655152793840620392772879347907,[191,8191,9343,24481,131071,524287,1149943,383582207],[],0⟩,
  ⟨678488718724999279151543647760900842975362566442563971252998201409536,672359675219939737920260561588453835040501312803616042943601544127683,[8191,9343,24481,131071,524287,1149943,381584383],[],1⟩]

set_option maxRecDepth 100000 in
private theorem G64 : Good 38 29 L64 :=
  of_all (by decide +kernel)

private def L65 : List St := [⟨544362652444377791181356623755741022671692053919810235238034435997696,539445219738991227894499108631194379795822879753952538180297387798723,[191,1951,8191,24481,131071,524287,1149943,306151423],[],1⟩]

set_option maxRecDepth 100000 in
private theorem G65 : Good 38 29 L65 :=
  of_all (by decide +kernel)

private def L63 : List St := L64 ++ (L65)

private theorem G63 : Good 38 29 L63 :=
  good_append G64 (G65)

private def L62 : List St := [⟨1778083032677247293095578166429632620855266882311840023445504,1762020945233337125120921318177882125329278249848123482935101,[191,1951,8191,9343,24481,131071,524287,1149943],[],1⟩]

set_option maxRecDepth 100000 in
private theorem G62 : Good 45 22 L62 :=
  of_expand 7 (m := L63) (by decide +kernel) G63

private def L60 : List St := L61 ++ (L62)

private theorem G60 : Good 45 22 L60 :=
  good_append G61 (G62)

private def L59 : List St := [⟨1546234453744919137884608438697564943036588635891695616,1532268073490022657749924403364238162525688881838598507,[191,1951,8191,9343,24481,131071,143743,524287],[],1⟩]

set_option maxRecDepth 100000 in
private theorem G59 : Good 48 19 L59 :=
  of_expand 3 (m := L60) (by decide +kernel) G60

private def L54 : List St := L55 ++ (L59)

private theorem G54 : Good 48 19 L54 :=
  good_append G55 (G59)

private def L53 : List St := [⟨2949208171357954288262574078936700712273766776832,2922574989442848397442477885898826716141519591061,[191,1951,8191,9343,24481,131071,143743],[],1⟩]

set_option maxRecDepth 100000 in
private theorem G53 : Good 49 18 L53 :=
  of_expand 1 (m := L54) (by decide +kernel) G54

private def L41 : List St := L42 ++ (L43 ++ (L44 ++ (L52 ++ (L53))))

private theorem G41 : Good 49 18 L41 :=
  good_append G42 (good_append G43 (good_append G44 (good_append G52 (G53))))

private def L40 : List St := [⟨156532952290712581624679769186106343424,155121625116876422766405690898813052437,[191,1951,1123,8191,9343,24481],[],1⟩]

set_option maxRecDepth 100000 in
private theorem G40 : Good 52 15 L40 :=
  of_expand 3 (m := L41) (by decide +kernel) G41

private def L27 : List St := L28 ++ (L39 ++ (L40))

private theorem G27 : Good 52 15 L27 :=
  good_append G28 (good_append G39 (G40))

private def L26 : List St := [⟨6393797577432913227051702033580032,6336408852451959591781613941375477,[191,1951,1123,8191,12241,9343],[],1⟩]

set_option maxRecDepth 100000 in
private theorem G26 : Good 53 14 L26 :=
  of_expand 1 (m := L27) (by decide +kernel) G27

private def L11 : List St := L12 ++ (L13 ++ (L21 ++ (L25 ++ (L26))))

private theorem G11 : Good 53 14 L11 :=
  good_append G12 (good_append G13 (good_append G21 (good_append G25 (G26))))

private def L10 : List St := [⟨55895092320503000658345984,55403850059015017136282779,[73,191,1951,1123,8191,6121],[],1⟩]

set_option maxRecDepth 100000 in
private theorem G10 : Good 54 13 L10 :=
  of_expand 1 (m := L11) (by decide +kernel) G11

private def L66 : List St := [⟨45974259284124660453605376,45569007184419993950328053,[73,191,1951,6737,6121],[],0⟩]

set_option maxRecDepth 100000 in
private theorem G66 : Good 54 13 L66 :=
  of_all (by decide +kernel)

private def L69 : List St := [⟨376621132055549218435935240192,373255737847584170447137082123,[73,191,1951,8191,6737,6121],[],0⟩,
  ⟨10149186266632940338411582852694016,10058122367778850641039002951968481,[73,191,1951,8191,6121,26947],[],0⟩,
  ⟨6169807385334007296417491104825344,6114302241681276296094552542256863,[73,191,1951,6737,6121,16381],[],0⟩,
  ⟨166263969419980828623858550292833370112,164762102506585352350859907356195687261,[73,191,1951,6121,16381,26947],[],0⟩,
  ⟨5878302629123012201348077228916736,5825402300587246148168468440693661,[73,191,8191,6737,6121,15607],[],0⟩]

set_option maxRecDepth 100000 in
private theorem G69 : Good 52 15 L69 :=
  of_all (by decide +kernel)

private def L72 : List St := [⟨4610595898624033532092719210430464,4569023486992277830443405022267643,[73,191,1951,8191,6737,12241],[],0⟩]

set_option maxRecDepth 100000 in
private theorem G72 : Good 50 17 L72 :=
  of_all (by decide +kernel)

private def L75 : List St := [⟨604320025624449323118456892349541777408,598866477463564847514047539673642235653,[73,191,1951,8191,6737,12241,131071],[],0⟩,
  ⟨158399530556475660981224972967523094359965696,156969491274452445746754514671398040029243483,[73,191,1951,6737,12241,131071,262111],[],0⟩]

set_option maxRecDepth 100000 in
private theorem G75 : Good 49 18 L75 :=
  of_all (by decide +kernel)

private def L76 : List St := [⟨150915631359142480563726002812666368988545024,149553128817543658675140549940079654582916731,[73,191,8191,6737,12241,131071,249727],[],0⟩,
  ⟨39556797966807553865519350049233607308325513330688,39199520147495185918999764685344218342382887279141,[73,191,6737,12241,131071,262111,249727],[],0⟩,
  ⟨134816545876507150595850311200474576038395904,133599325857914291137366323483173825425120811,[1951,8191,6737,12241,131071,223087],[],0⟩,
  ⟨35337034472783042256979516769378792074576027189248,35017852899943772764306224414498174556003840892021,[1951,6737,12241,131071,262111,223087],[],0⟩,
  ⟨33667466368648377704000506515472114924916532314112,33363358848519362182861079864482549901939144768597,[8191,6737,12241,131071,249727,223087],[],0⟩,
  ⟨90348261110957671603501779233825893889605632,89532334980235335397892649323828535156830459,[191,1951,8191,6737,12241,131071,149503],[],0⟩]

set_option maxRecDepth 100000 in
private theorem G76 : Good 49 18 L76 :=
  of_all (by decide +kernel)

private def L74 : List St := L75 ++ (L76)

private theorem G74 : Good 49 18 L74 :=
  good_append G75 (G76)

private def L73 : List St := [⟨604320025624449323118456892349541777408,598866477463564847514047539673642235653,[73,191,1951,8191,6737,12241,131071],[],0⟩]

set_option maxRecDepth 100000 in
private theorem G73 : Good 50 17 L73 :=
  of_expand 1 (m := L74) (by decide +kernel) G74

private def L77 : List St := [⟨496985353104481822491338389130720575488,492499610686384619621325070755251506613,[73,191,1951,8191,12241,107791],[],0⟩,
  ⟨451506435160454355730775806839034478592,447430763010692791101831323615603476061,[73,191,1951,8191,6737,97927],[],0⟩]

set_option maxRecDepth 100000 in
private theorem G77 : Good 50 17 L77 :=
  of_all (by decide +kernel)

private def L71 : List St := L72 ++ (L73 ++ (L77))

private theorem G71 : Good 50 17 L71 :=
  good_append G72 (good_append G73 (G77))

private def L70 : List St := [⟨4610595898624033532092719210430464,4569023486992277830443405022267643,[73,191,1951,8191,6737,12241],[],0⟩]

set_option maxRecDepth 100000 in
private theorem G70 : Good 52 15 L70 :=
  of_expand 2 (m := L71) (by decide +kernel) G71

private def L68 : List St := L69 ++ (L70)

private theorem G68 : Good 52 15 L68 :=
  good_append G69 (G70)

private def L67 : List St := [⟨376621132055549218435935240192,373255737847584170447137082123,[73,191,1951,8191,6737,6121],[],0⟩]

set_option maxRecDepth 100000 in
private theorem G67 : Good 54 13 L67 :=
  of_expand 2 (m := L68) (by decide +kernel) G68

private def L80 : List St := [⟨41921319240377250493759488,41551196546518038123328667,[73,191,1951,1123,6143,6121],[],0⟩,
  ⟨654307950703808125706598088704,648489524501507020990790505869,[73,191,1123,6143,6121,15607],[],0⟩,
  ⟨513200790140698300544603652096,508628196925927304667666212747,[73,191,1951,1123,6143,12241],[],0⟩]

set_option maxRecDepth 100000 in
private theorem G80 : Good 53 14 L80 :=
  of_all (by decide +kernel)

private def L83 : List St := [⟨8010037932516019074900173801914368,7938160269422947443948266582342429,[73,191,1123,6143,15607,12241],[],0⟩]

set_option maxRecDepth 100000 in
private theorem G83 : Good 52 15 L83 :=
  of_all (by decide +kernel)

private def L86 : List St := [⟨196822652077783620708447070660639850496,195048535979991241645252858194735822959,[73,191,1123,15607,12241,24571],[],0⟩]

set_option maxRecDepth 100000 in
private theorem G86 : Good 50 17 L86 :=
  of_all (by decide +kernel)

private def L89 : List St := [⟨25797938653139254733497574445631386484211712,25565206659433432033684937376442219051059089,[73,191,1123,15607,12241,24571,131071],[],0⟩,
  ⟨5755210538251530059986506887927014747989822406656,5703265258033026052098671624498365321443618987743,[1123,15607,12241,24571,131071,223087],[],0⟩,
  ⟨3856895020398931139676821369919674804935587790848,3822075091205276389331999192590241074790486982767,[191,1123,15607,12241,24571,131071,149503],[],0⟩]

set_option maxRecDepth 100000 in
private theorem G89 : Good 49 18 L89 :=
  of_all (by decide +kernel)

private def L92 : List St := [⟨3708298893756849032411875341112838018786528329728,3674819500846939820817973953301933893056386630127,[73,191,15607,12241,24571,131071,143743],[],0⟩,
  ⟨1944216610409990865505157298841367619193551364936433664,1926660091640539537837193110054811014988853777149394449,[73,191,15607,12241,24571,131071,143743,524287],[],0⟩,
  ⟨1852013466715620571163268430359938014694443124546076672,1835289379571481226132375005679911730671899779977916721,[73,191,12241,24571,131071,143743,499423],[],0⟩,
  ⟨970988436437399278014047678816551181848120196882013446209536,962218362947393177605264494602903881538778319945282023902927,[73,191,12241,24571,131071,143743,524287,499423],[],0⟩,
  ⟨1452585176271282848184120513617992006014908585094414336,1439467221496255644152429395221853827183010263273677297,[73,191,15607,24571,131071,143743,391711],[],0⟩,
  ⟨761572976896918341908756175843749792849544392261980303392768,754693951156607382905744750332680077492298901900966449012239,[73,191,15607,24571,131071,143743,524287,391711],[],0⟩]

set_option maxRecDepth 100000 in
private theorem G92 : Good 48 19 L92 :=
  of_all (by decide +kernel)

private def L93 : List St := [⟨725455899074109165171506203393152039611989705202192785342464,718903038161324482569538745849883903933220534714929736699631,[73,191,24571,131071,143743,499423,391711],[],0⟩]

set_option maxRecDepth 100000 in
private theorem G93 : Good 48 19 L93 :=
  of_all (by decide +kernel)

private def L91 : List St := L92 ++ (L93)

private theorem G91 : Good 48 19 L91 :=
  good_append G92 (G93)

private def L90 : List St := [⟨3708298893756849032411875341112838018786528329728,3674819500846939820817973953301933893056386630127,[73,191,15607,12241,24571,131071,143743],[],0⟩]

set_option maxRecDepth 100000 in
private theorem G90 : Good 49 18 L90 :=
  of_expand 1 (m := L91) (by decide +kernel) G91

private def L94 : List St := [⟨827276983610427936942700446098180807935049032022360064,819804457985441263806819355320268526400270124155142049,[15607,12241,24571,131071,223087,143743],[],0⟩]

set_option maxRecDepth 100000 in
private theorem G94 : Good 49 18 L94 :=
  of_all (by decide +kernel)

private def L88 : List St := L89 ++ (L90 ++ (L94))

private theorem G88 : Good 49 18 L88 :=
  good_append G89 (good_append G90 (G94))

private def L87 : List St := [⟨25797938653139254733497574445631386484211712,25565206659433432033684937376442219051059089,[73,191,1123,15607,12241,24571,131071],[],0⟩]

set_option maxRecDepth 100000 in
private theorem G87 : Good 50 17 L87 :=
  of_expand 1 (m := L88) (by decide +kernel) G88

private def L95 : List St := [⟨19274448672673194408736804735655139279372288,19100517982912602320594676644435894934905993,[73,191,1123,15607,24571,97927],[],0⟩,
  ⟨2526340536424620937541950470311790415625884532736,2503523992538337698762664862462857185013063408503,[73,191,1123,15607,24571,131071,97927],[],0⟩]

set_option maxRecDepth 100000 in
private theorem G95 : Good 50 17 L95 :=
  of_all (by decide +kernel)

private def L85 : List St := L86 ++ (L87 ++ (L95))

private theorem G85 : Good 50 17 L85 :=
  good_append G86 (good_append G87 (G95))

private def L84 : List St := [⟨196822652077783620708447070660639850496,195048535979991241645252858194735822959,[73,191,1123,15607,12241,24571],[],0⟩]

set_option maxRecDepth 100000 in
private theorem G84 : Good 52 15 L84 :=
  of_expand 2 (m := L85) (by decide +kernel) G85

private def L98 : List St := [⟨196101748663857178991706055018467557376,194334101555743176375297514202325004349,[73,191,1123,6143,15607,24481],[],0⟩,
  ⟨43747946905922570346901720401959890439897088,43353411713766077988035996550854078245205363,[1123,6143,15607,24481,223087],[],0⟩,
  ⟨29317995832241303687976022049480973697941504,29053531184888272097636104265790195125188547,[191,1123,6143,15607,24481,149503],[],0⟩,
  ⟨28188449759937486336983795172574600567455744,27934166759927191401714390583984803100138307,[73,191,6143,15607,24481,143743],[],0⟩,
  ⟨6288504880044933951945040897459322491392567017472,6231749459971877348234258252209417769200554493709,[6143,15607,24481,223087,143743],[],0⟩,
  ⟨4214285992909693957324425313480593083236903550976,4176241733109394896130506535477480017879977311421,[191,6143,15607,24481,149503,143743],[],0⟩,
  ⟨25703448400869088164800896043380579680387072,25471565025012813870686620484012940645027779,[73,191,1123,6143,15607,24481,131071],[],0⟩,
  ⟨5734130896853083140509102296525686759738191118336,5682375026735033607969866103916994889677312133773,[1123,6143,15607,24481,131071,223087],[],0⟩,
  ⟨3842768349723532156990393162069570184536588812288,3808075385934490712109261822221386665253588043837,[191,1123,6143,15607,24481,131071,149503],[],0⟩]

set_option maxRecDepth 100000 in
private theorem G98 : Good 49 18 L98 :=
  of_all (by decide +kernel)

private def L99 : List St := [⟨3694716486934526209161140000859698045577559277568,3661359171390416904214106888233472127138228036797,[73,191,6143,15607,24481,131071,143743],[],0⟩,
  ⟨824246911637249582949340400511788317591806544114089984,816801633467973935910412463375340596426885878044932339,[6143,15607,24481,131071,223087,143743],[],0⟩]

set_option maxRecDepth 100000 in
private theorem G99 : Good 49 18 L99 :=
  of_all (by decide +kernel)

private def L97 : List St := L98 ++ (L99)

private theorem G97 : Good 49 18 L97 :=
  good_append G98 (G99)

private def L96 : List St := [⟨196101748663857178991706055018467557376,194334101555743176375297514202325004349,[73,191,1123,6143,15607,24481],[],0⟩]

set_option maxRecDepth 100000 in
private theorem G96 : Good 52 15 L96 :=
  of_expand 3 (m := L97) (by decide +kernel) G97

private def L82 : List St := L83 ++ (L84 ++ (L96))

private theorem G82 : Good 52 15 L82 :=
  good_append G83 (good_append G84 (G96))

private def L81 : List St := [⟨8010037932516019074900173801914368,7938160269422947443948266582342429,[73,191,1123,6143,15607,12241],[],0⟩]

set_option maxRecDepth 100000 in
private theorem G81 : Good 53 14 L81 :=
  of_expand 1 (m := L82) (by decide +kernel) G82

private def L100 : List St := [⟨391712806982085028613688655872,388212829334118030186259735781,[191,1951,1123,6143,6121,9343],[],0⟩,
  ⟨6113853491376383126602452540850176,6058837627417580097116955696334067,[191,1123,6143,6121,15607,9343],[],0⟩]

set_option maxRecDepth 100000 in
private theorem G100 : Good 53 14 L100 :=
  of_all (by decide +kernel)

private def L103 : List St := [⟨4795348183074684920288776525185024,4752113243878938807510005425695221,[191,1951,1123,6143,12241,9343],[],0⟩,
  ⟨1197532711062874915773875584081405673472,1186730984054155751583051124942590454667,[191,1123,6143,12241,9343,249727],[],0⟩,
  ⟨689302529227887509181989892836196089856,683083014014890301007910709905708152203,[191,1951,6143,12241,9343,143743],[],0⟩,
  ⟨172138142019021891892999971958197577127559168,170584271840896510199802517852622779725198581,[191,6143,12241,9343,249727,143743],[],0⟩,
  ⟨628535877051965101872090516709051465728,622864234988456388439143921151298311691,[191,1951,1123,6143,12241,9343,131071],[],0⟩,
  ⟨156963007504433140960313420556718004433321984,155546016810962248515742093997350273483658357,[191,1123,6143,12241,9343,131071,249727],[],0⟩]

set_option maxRecDepth 100000 in
private theorem G103 : Good 49 18 L103 :=
  of_all (by decide +kernel)

private def L104 : List St := [⟨90348261110957671603501779233825893889605632,89532373729945686643407864658051073217399413,[191,1951,6143,12241,9343,131071,143743],[],0⟩,
  ⟨469598856872137744874039307558319030272,465360193633332840603032301322055906867,[191,1951,1123,6143,9343,97927],[],0⟩,
  ⟨117271983328965214751904088197923894791766016,116213005075471310285273447512253055454175309,[191,1123,6143,9343,97927,249727],[],0⟩,
  ⟨67502018082228567999173906225663010687418368,66892270313436162506801672088936282220783181,[191,1951,6143,9343,97927,143743],[],0⟩]

set_option maxRecDepth 100000 in
private theorem G104 : Good 49 18 L104 :=
  of_all (by decide +kernel)

private def L102 : List St := L103 ++ (L104)

private theorem G102 : Good 49 18 L102 :=
  good_append G103 (G104)

private def L101 : List St := [⟨4795348183074684920288776525185024,4752113243878938807510005425695221,[191,1951,1123,6143,12241,9343],[],0⟩]

set_option maxRecDepth 100000 in
private theorem G101 : Good 53 14 L101 :=
  of_expand 4 (m := L102) (by decide +kernel) G102

private def L79 : List St := L80 ++ (L81 ++ (L100 ++ (L101)))

private theorem G79 : Good 53 14 L79 :=
  good_append G80 (good_append G81 (good_append G100 (G101)))

private def L78 : List St := [⟨41921319240377250493759488,41551196546518038123328667,[73,191,1951,1123,6143,6121],[],0⟩]

set_option maxRecDepth 100000 in
private theorem G78 : Good 54 13 L78 :=
  of_expand 1 (m := L79) (by decide +kernel) G79

private def L107 : List St := [⟨343419447217170436044877725696,340345850912529250268185111397,[73,191,1951,1123,8191,6143,6121],[],0⟩,
  ⟨45012673785648963393274213262426112,44609471024956121361901290735916187,[73,191,1951,1123,8191,6143,6121,131071],[],0⟩,
  ⟨8438502657020311954494735475802112,8362637902771756208339576372135687,[73,191,1951,1123,8191,6121,24571],[],0⟩,
  ⟨1106051420260966328499533968284334424064,1096099312554196857983276614672196630777,[73,191,1951,1123,8191,6121,24571,131071],[],0⟩,
  ⟨5625897384311686083287186902351872,5575205383798141648643140309794257,[73,191,1951,1123,6143,6121,16381],[],0⟩]

set_option maxRecDepth 100000 in
private theorem G107 : Good 50 17 L107 :=
  of_all (by decide +kernel)

private def L110 : List St := [⟨737397621956501318308618161665064566784,730747744859806224029305043545043059247,[73,191,1951,1123,6143,6121,16381,131071],[],0⟩,
  ⟨184148833335953161218574596276293244133834752,182487442080604828908166260609372968056575569,[73,191,1123,6143,6121,16381,131071,249727],[],0⟩,
  ⟨164504560687031966098833008449535924074708992,163020322157539591100025574249333020958235489,[1951,1123,6143,6121,16381,131071,223087],[],0⟩,
  ⟨41081394931251118829929369534085707247328927154176,40710575991435889466636086580563187324837273961503,[1123,6143,6121,16381,131071,249727,223087],[],0⟩,
  ⟨110243894072984773092411649641573812992475136,109248980099775609911053191925114572486604241,[191,1951,1123,6143,6121,16381,131071,149503],[],0⟩,
  ⟨27530987179058341414821776441690945170984830763008,27282420053376663736257580459883086843362217292207,[191,1123,6143,6121,16381,131071,249727,149503],[],0⟩,
  ⟨105996483770515325498954009030383041087799296,105039873089383126060644394874295124465341521,[73,191,1951,6143,6121,16381,131071,143743],[],0⟩]

set_option maxRecDepth 100000 in
private theorem G110 : Good 49 18 L110 :=
  of_all (by decide +kernel)

private def L113 : List St := [⟨26470289899043251206202786767139496084773942591488,26231292386992379921746542798773098547356342014767,[73,191,6143,6121,16381,131071,249727,143743],[],0⟩,
  ⟨23620816131991043300357469177230463610240197219399499776,23407519992825037215550449213027973261831979153219347217,[6143,6121,16381,131071,249727,143743,892351],[],0⟩,
  ⟨20739154492421598801045408998612589508467366733119750144,20551876578407498767749433577782338661572578336123752529,[73,191,6143,16381,131071,249727,143743,783487],[],0⟩,
  ⟨18506625989621398533310472810729941473059871639032875280498688,18339487616618509932899974802567647686992951850818366693005679,[6143,16381,131071,249727,143743,892351,783487],[],0⟩,
  ⟨13878055350589588088397646668570032123293960813406060544,13752725591699073892032729684340351518097814485896146129,[73,191,6143,6121,16381,131071,249727,143743,524287],[],0⟩,
  ⟨14552168011189126740203473957849152863650841665956446528864256,14420736731864673008190435463297815412386379628919579634923917,[73,191,6143,6121,16381,131071,249727,143743,1048573],[],0⟩,
  ⟨12384110448209320109857816799991805305285612519764524938559488,12272258434478260286629298366550797017526102854303911894359279,[6143,6121,16381,131071,249727,143743,524287,892351],[],0⟩,
  ⟨12985656229120639624874050393234607256184555862299566972925076570112,12868358843416172823531743276109268881058398248246015806803992258867,[6143,6121,16381,131071,249727,143743,1048573,892351],[],0⟩]

set_option maxRecDepth 100000 in
private theorem G113 : Good 47 20 L113 :=
  of_all (by decide +kernel)

private def L114 : List St := [⟨10873289830522735192202495393064597328215338769773887563497472,10775081715663532306447047282194768989859902378111313842171823,[73,191,6143,16381,131071,249727,143743,524287,783487],[],0⟩,
  ⟨11401449010750546531428539404287317078836070635176884378006798204928,11298459759838457061168099709832815504004367416323314689427634958579,[73,191,6143,16381,131071,249727,143743,1048573,783487],[],0⟩,
  ⟨9702801926846623794232281168991979555027613981885268115062096134144,9615154944054068717190329089313784302870473747010009018375868425873,[6143,16381,131071,249727,143743,524287,892351,783487],[],0⟩]

set_option maxRecDepth 100000 in
private theorem G114 : Good 47 20 L114 :=
  of_all (by decide +kernel)

private def L112 : List St := L113 ++ (L114)

private theorem G112 : Good 47 20 L112 :=
  good_append G113 (G114)

private def L111 : List St := [⟨26470289899043251206202786767139496084773942591488,26231292386992379921746542798773098547356342014767,[73,191,6143,6121,16381,131071,249727,143743],[],0⟩]

set_option maxRecDepth 100000 in
private theorem G111 : Good 49 18 L111 :=
  of_expand 2 (m := L112) (by decide +kernel) G112

private def L115 : List St := [⟨23646543571396722934910651966570091870194969346048,23433030167891213443490976119321876431599643895327,[1951,6143,6121,16381,131071,223087,143743],[],0⟩,
  ⟨5905204032997760825089367294307615902560049304849874944,5851860324736969059602670993349894235634084271048325729,[6143,6121,16381,131071,249727,223087,143743],[],0⟩]

set_option maxRecDepth 100000 in
private theorem G115 : Good 49 18 L115 :=
  of_all (by decide +kernel)

private def L116 : List St := [⟨15846898309627123223395620166078386174790345949184,15703776146482045495444518966891743992941953414063,[191,1951,6143,6121,16381,131071,149503,143743],[],0⟩]

set_option maxRecDepth 100000 in
private theorem G116 : Good 49 18 L116 :=
  of_all (by decide +kernel)

private def L109 : List St := L110 ++ (L111 ++ (L115 ++ (L116)))

private theorem G109 : Good 49 18 L109 :=
  good_append G110 (good_append G111 (good_append G115 (G116)))

private def L108 : List St := [⟨737397621956501318308618161665064566784,730747744859806224029305043545043059247,[73,191,1951,1123,6143,6121,16381,131071],[],0⟩]

set_option maxRecDepth 100000 in
private theorem G108 : Good 50 17 L108 :=
  of_expand 1 (m := L109) (by decide +kernel) G109

private def L119 : List St := [⟨5360090732165596165788451542663168,5311777695191844008935565033572979,[73,191,1123,8191,6143,6121,15607],[],0⟩,
  ⟨1404944101989388742207142610750528290816,1392275363464429425026109886514847098669,[73,191,1123,6143,6121,15607,262111],[],0⟩,
  ⟨1195771921257358517433414077749640822784,1184988550687262904421408396644695166173,[1123,8191,6143,6121,15607,223087],[],0⟩,
  ⟨313426169824608755721507030747113855341559808,310598534009189167140799776252937694700771203,[1123,6143,6121,15607,262111,223087],[],0⟩,
  ⟨801355004821685289170036659434314268672,794126700764266254867893779214261079437,[191,1123,8191,6143,6121,15607,149503],[],0⟩,
  ⟨210044763023821574514936648877646981590155264,208149343664022592329678506363629185792311507,[191,1123,6143,6121,15607,262111,149503],[],0⟩,
  ⟨770480882204411455255095178548574420992,763530861239961233376424924620880720397,[73,191,8191,6143,6121,15607,143743],[],0⟩,
  ⟨201952284996362695359823507439723938635055104,200129837570467478841528113417303666503978067,[73,191,6143,6121,15607,262111,143743],[],0⟩,
  ⟨171885039049217742729948673192044370430263296,170333809241439231670246507158898417271205539,[8191,6143,6121,15607,223087,143743],[],0⟩,
  ⟨45053131355268560982432306627713134022217173041152,44646365074082878452319982237926023049372955032829,[6143,6121,15607,262111,223087,143743],[],0⟩]

set_option maxRecDepth 100000 in
private theorem G119 : Good 49 18 L119 :=
  of_all (by decide +kernel)

private def L120 : List St := [⟨115189973813088330206457749573726070235987968,114150154347957924273475655505595530341512691,[191,8191,6143,6121,15607,149503,143743],[],0⟩,
  ⟨30192674416096208407075053656268487721695278268416,29920011106297599489244977540227150053344232950701,[191,6143,6121,15607,262111,149503,143743],[],0⟩]

set_option maxRecDepth 100000 in
private theorem G120 : Good 49 18 L120 :=
  of_all (by decide +kernel)

private def L118 : List St := L119 ++ (L120)

private theorem G118 : Good 49 18 L118 :=
  good_append G119 (G120)

private def L117 : List St := [⟨5360090732165596165788451542663168,5311777695191844008935565033572979,[73,191,1123,8191,6143,6121,15607],[],0⟩]

set_option maxRecDepth 100000 in
private theorem G117 : Good 50 17 L117 :=
  of_expand 1 (m := L118) (by decide +kernel) G118

private def L123 : List St := [⟨702557812446409020642223920599946756096,696220014286490186095193444515443930509,[73,191,1123,8191,6143,6121,15607,131071],[],0⟩,
  ⟨184148833335953161218574596276293244133834752,182486924164646229167597248935387524069644499,[73,191,1123,6143,6121,15607,131071,262111],[],0⟩,
  ⟨156732217263044495597032449998800921923944448,155317634327130236145418419956616840125461283,[1123,8191,6143,6121,15607,131071,223087],[],0⟩]

set_option maxRecDepth 100000 in
private theorem G123 : Good 49 18 L123 :=
  of_all (by decide +kernel)

private def L124 : List St := [⟨41081394931251118829929369534085707247328927154176,40710460451118433326311767473248796582124782348413,[1123,6143,6121,15607,131071,262111,223087],[],0⟩]

set_option maxRecDepth 100000 in
private theorem G124 : Good 49 18 L124 :=
  of_all (by decide +kernel)

private def L125 : List St := [⟨105035203191987934222095045025374439823376384,104086980795873142291789705535392413942887027,[191,1123,8191,6143,6121,15607,131071,149503],[],0⟩,
  ⟨27530987179058341414821776441690945170984830763008,27282342623387105199243291507587241010984061533997,[191,1123,6143,6121,15607,131071,262111,149503],[],0⟩]

set_option maxRecDepth 100000 in
private theorem G125 : Good 49 18 L125 :=
  of_all (by decide +kernel)

private def L128 : List St := [⟨100988470192296618263195835242718746508263424,100076753513582958819881391294983456903155187,[73,191,8191,6143,6121,15607,131071,143743],[],0⟩]

set_option maxRecDepth 100000 in
private theorem G128 : Good 48 19 L128 :=
  of_all (by decide +kernel)

private def L131 : List St := [⟨52947043060178809395974418067734526169324414042112,52468940869375868730799154997872991669384523526669,[73,191,8191,6143,6121,15607,131071,143743,524287],[],0⟩,
  ⟨55518892729783934883574479450956663043473178129793548288,55017514734224062802660262353584676493741537987929893337,[73,191,8191,6143,6121,15607,131071,143743,1048573],[],0⟩,
  ⟨55512221402358352353590586674280128493175843253624242176,55010903647674521443200181660054944496791195537965533043,[73,191,6143,6121,15607,131071,143743,524287,1048447],[],0⟩,
  ⟨58208672044756506960813895831396611454603366663825786115457024,57682948270553015973260744083828793315833834278831132879497639,[73,191,6143,6121,15607,131071,143743,1048573,1048447],[],0⟩,
  ⟨47247399768836680922116563911579039896248979519306727424,46820711853728425837797356761506961989166948953546608819,[8191,6143,6121,15607,131071,143743,524287,892351],[],0⟩,
  ⟨49542394965208153861227453887020080180169377450477532401893376,49094934290599576666016687771483639653866755165067228249165287,[8191,6143,6121,15607,131071,143743,1048573,892351],[],0⟩]

set_option maxRecDepth 100000 in
private theorem G131 : Good 47 20 L131 :=
  of_all (by decide +kernel)

private def L132 : List St := [⟨49536441792837280439431267199967221221142450079058099754237952,49089034880906006884361125304531689776656120129499081376454093,[6143,6121,15607,131071,143743,524287,1048447,892351],[],0⟩,
  ⟨51942624916482558499496201572938429024738223449198267891700306280448,51473436572176254356755198243948707544177637852549240256152597659289,[6143,6121,15607,131071,143743,1048573,1048447,892351],[],0⟩,
  ⟨41483372873133375016033204863053188439351646509026246656,41108733074924691264287637551818516624071072184339314803,[73,191,8191,6143,15607,131071,143743,524287,783487],[],0⟩,
  ⟨43498386227072955574062001756071134014604713386555687561068544,43105507566573008293067880970622997432052076373549228340926119,[73,191,8191,6143,15607,131071,143743,1048573,783487],[],0⟩,
  ⟨43493159322090940768809981572258389312861355079095550253989888,43100327866205567781968580728291468298957443418454001587260941,[73,191,6143,15607,131071,143743,524287,1048447,783487],[],0⟩,
  ⟨45605796043002186125714157617149268315344282540707537512027192819712,45193840091650770825842140600006769788642703317618567806358966687193,[73,191,6143,15607,131071,143743,1048573,1048447,783487],[],0⟩,
  ⟨37017770750086313462307262425955238810232320465622589255974912,36683419068142123174378337657002805128006445334767371903771853,[8191,6143,15607,131071,143743,524287,892351,783487],[],0⟩,
  ⟨38815871946501006052425375391033588580200545199919740906494637375488,38465242782538990523327416652016402381489102404013027459253763215769,[8191,6143,15607,131071,143743,1048573,892351,783487],[],0⟩,
  ⟨38811207707386495176929124675967918220110455927541072460248384536576,38460620671736404615807444981471620028042973591900846770393887962291,[6143,15607,131071,143743,524287,1048447,892351,783487],[],0⟩]

set_option maxRecDepth 100000 in
private theorem G132 : Good 47 20 L132 :=
  of_all (by decide +kernel)

private def L130 : List St := L131 ++ (L132)

private theorem G130 : Good 47 20 L130 :=
  good_append G131 (G132)

private def L129 : List St := [⟨52947043060178809395974418067734526169324414042112,52468940869375868730799154997872991669384523526669,[73,191,8191,6143,6121,15607,131071,143743,524287],[],0⟩]

set_option maxRecDepth 100000 in
private theorem G129 : Good 48 19 L129 :=
  of_expand 1 (m := L130) (by decide +kernel) G130

private def L133 : List St := [⟨50436065737317546279478316820259567256142952267776,49980632470014142042701624084714522996944472957101,[73,191,8191,6143,6121,131071,143743,499423],[],0⟩]

set_option maxRecDepth 100000 in
private theorem G133 : Good 48 19 L133 :=
  of_all (by decide +kernel)

private def L136 : List St := [⟨26443024033286741703775127769060247997588676158567743488,26204195855806304489141906386502723118499026893259611987,[73,191,8191,6143,6121,131071,143743,524287,499423],[],0⟩,
  ⟨27727467482679611895294300825314580483823548514294013060186112,27477012261110384117092996205414319888533880126545911120044551,[73,191,8191,6143,6121,131071,143743,499423,1048573],[],0⟩,
  ⟨27724135661651417765839625159215678892575852341098033524506624,27473710532432552522727364325209620545420949249157360408934189,[73,191,6143,6121,131071,143743,524287,499423,1048447],[],0⟩]

set_option maxRecDepth 100000 in
private theorem G136 : Good 47 20 L136 :=
  of_all (by decide +kernel)

private def L137 : List St := [⟨23596485382151490532847142814976450421144250347450243037003776,23383340376124611617190269305902091477515725147227108016211437,[8191,6143,6121,131071,143743,524287,499423,892351],[],0⟩,
  ⟨20717792013791762684007367305525475583134756706123924209926144,20530646798478114085284324809041859027943447083519293616858669,[73,191,8191,6143,131071,143743,524287,499423,783487],[],0⟩]

set_option maxRecDepth 100000 in
private theorem G137 : Good 47 20 L137 :=
  of_all (by decide +kernel)

private def L135 : List St := L136 ++ (L137)

private theorem G135 : Good 47 20 L135 :=
  good_append G136 (G137)

private def L134 : List St := [⟨26443024033286741703775127769060247997588676158567743488,26204195855806304489141906386502723118499026893259611987,[73,191,8191,6143,6121,131071,143743,524287,499423],[],0⟩]

set_option maxRecDepth 100000 in
private theorem G134 : Good 48 19 L134 :=
  of_expand 1 (m := L135) (by decide +kernel) G135

private def L127 : List St := L128 ++ (L129 ++ (L133 ++ (L134)))

private theorem G127 : Good 48 19 L127 :=
  good_append G128 (good_append G129 (good_append G133 (G134)))

private def L126 : List St := [⟨100988470192296618263195835242718746508263424,100076753513582958819881391294983456903155187,[73,191,8191,6143,6121,15607,131071,143743],[],0⟩]

set_option maxRecDepth 100000 in
private theorem G126 : Good 49 18 L126 :=
  of_expand 1 (m := L127) (by decide +kernel) G127

private def L138 : List St := [⟨26470289899043251206202786767139496084773942591488,26231217940198742919237931353719408872342909219757,[73,191,6143,6121,15607,131071,262111,143743],[],0⟩,
  ⟨22529315838259067975099832492627639721035470733312,22325822711084681534250879939823974450154181202269,[8191,6143,6121,15607,131071,223087,143743],[],0⟩]

set_option maxRecDepth 100000 in
private theorem G138 : Good 49 18 L138 :=
  of_all (by decide +kernel)

private def L122 : List St := L123 ++ (L124 ++ (L125 ++ (L126 ++ (L138))))

private theorem G122 : Good 49 18 L122 :=
  good_append G123 (good_append G124 (good_append G125 (good_append G126 (G138))))

private def L121 : List St := [⟨702557812446409020642223920599946756096,696220014286490186095193444515443930509,[73,191,1123,8191,6143,6121,15607,131071],[],0⟩]

set_option maxRecDepth 100000 in
private theorem G121 : Good 50 17 L121 :=
  of_expand 1 (m := L122) (by decide +kernel) G122

private def L139 : List St := [⟨4204140872832600478061393117970432,4166173561020270552532853948610677,[73,191,1951,1123,8191,6143,12241],[],0⟩]

set_option maxRecDepth 100000 in
private theorem G139 : Good 50 17 L139 :=
  of_all (by decide +kernel)

private def L106 : List St := L107 ++ (L108 ++ (L117 ++ (L121 ++ (L139))))

private theorem G106 : Good 50 17 L106 :=
  good_append G107 (good_append G108 (good_append G117 (good_append G121 (G139))))

private def L105 : List St := [⟨343419447217170436044877725696,340345850912529250268185111397,[73,191,1951,1123,8191,6143,6121],[],0⟩]

set_option maxRecDepth 100000 in
private theorem G105 : Good 54 13 L105 :=
  of_expand 4 (m := L106) (by decide +kernel) G106

private def L140 : List St := [⟨5108989591146719084544,5064429117594466572587,[73,1951,1123,3061,4583],[],0⟩,
  ⟨41852842730673922740584448,41482738902216275696060117,[73,1951,1123,3061,8191,4583],[],0⟩]

set_option maxRecDepth 100000 in
private theorem G140 : Good 54 13 L140 :=
  of_all (by decide +kernel)

private def L141 : List St := [⟨31277234277000214235578368,30999370628795729890805027,[73,1951,1123,6121,4583],[],0⟩]

set_option maxRecDepth 100000 in
private theorem G141 : Good 54 13 L141 :=
  of_all (by decide +kernel)

private def L144 : List St := [⟨256223103197185755017857990656,253915844820465823535583976157,[73,1951,1123,8191,6121,4583],[],0⟩]

set_option maxRecDepth 100000 in
private theorem G144 : Good 50 17 L144 :=
  of_all (by decide +kernel)

private def L147 : List St := [⟨33583674582261531281700682551263232,33281003696463275956632527338874147,[73,1951,1123,8191,6121,4583,131071],[],0⟩,
  ⟨8802684112105734487309129304876708265984,8723317159883685724268908373319641544317,[73,1951,1123,6121,4583,131071,262111],[],0⟩,
  ⟨8386783886079007683916548052161864400896,8311165210106684514821971154755024107869,[73,1123,8191,6121,4583,131071,249727],[],0⟩,
  ⟨2198276697947940862046734243048250601847652352,2178447824386273184864501681343994123937651459,[73,1123,6121,4583,131071,262111,249727],[],0⟩,
  ⟨5020893684746427972739378844144058236928,4975609895632349145344432734743701598941,[1951,1123,8191,6121,4583,131071,149503],[],0⟩,
  ⟨1316036485496255728790664067596287392597671936,1304162085354090666835374608536406369800024451,[1951,1123,6121,4583,131071,262111,149503],[],0⟩,
  ⟨1253857738104355964776259599990407375391555584,1242544132406579655019429153549340369198739107,[1123,8191,6121,4583,131071,249727,149503],[],0⟩,
  ⟨328651159450008950639434956272685657978631417233408,325684485089220999956797594865971153511050706074877,[1123,6121,4583,131071,262111,249727,149503],[],0⟩,
  ⟨4827451719152601552556782912648782020608,4783911314340720675834229377271786512221,[73,1951,8191,6121,4583,131071,143743],[],0⟩,
  ⟨1265333025010526698143763482800197552985604096,1253915778513160637063585696306085234504758531,[73,1951,6121,4583,131071,262111,143743],[],0⟩,
  ⟨1205549862920540880516900283209955036442394624,1194671820796365152214054599697951430337413667,[73,8191,6121,4583,131071,249727,143743],[],0⟩]

set_option maxRecDepth 100000 in
private theorem G147 : Good 49 18 L147 :=
  of_all (by decide +kernel)

private def L148 : List St := [⟨315989085669828811274045767032727734511988939685888,313136625620756066411978065181429747357169833671037,[73,6121,4583,131071,262111,249727,143743],[],0⟩,
  ⟨721723341820190542513449272572643507208978432,715209093227880763199244794590263898936576163,[1951,8191,6121,4583,131071,149503,143743],[],0⟩]

set_option maxRecDepth 100000 in
private theorem G148 : Good 49 18 L148 :=
  of_all (by decide +kernel)

private def L149 : List St := [⟨189172348571173783479285215732560734961559754768384,187464170635053054722917252354848660814164914660093,[1951,6121,4583,131071,262111,149503,143743],[],0⟩,
  ⟨180234526706072543800798659941021117768283765866496,178607021224518979351457804818642832689734355457501,[8191,6121,4583,131071,249727,149503,143743],[],0⟩]

set_option maxRecDepth 100000 in
private theorem G149 : Good 49 18 L149 :=
  of_all (by decide +kernel)

private def L146 : List St := L147 ++ (L148 ++ (L149))

private theorem G146 : Good 49 18 L146 :=
  good_append G147 (good_append G148 (G149))

private def L145 : List St := [⟨33583674582261531281700682551263232,33281003696463275956632527338874147,[73,1951,1123,8191,6121,4583,131071],[],0⟩]

set_option maxRecDepth 100000 in
private theorem G145 : Good 50 17 L145 :=
  of_expand 1 (m := L146) (by decide +kernel) G146

private def L150 : List St := [⟨18788327711243237043949490738823168,18618887153150297442393766219664339,[73,1951,1123,8191,6121,73327],[],0⟩,
  ⟨2462623689768073565824547650119030276096,2440396158050562636071993332177624577069,[73,1951,1123,8191,6121,131071,73327],[],0⟩]

set_option maxRecDepth 100000 in
private theorem G150 : Good 50 17 L150 :=
  of_all (by decide +kernel)

private def L143 : List St := L144 ++ (L145 ++ (L150))

private theorem G143 : Good 50 17 L143 :=
  good_append G144 (good_append G145 (G150))

private def L142 : List St := [⟨256223103197185755017857990656,253915844820465823535583976157,[73,1951,1123,8191,6121,4583],[],0⟩]

set_option maxRecDepth 100000 in
private theorem G142 : Good 54 13 L142 :=
  of_expand 4 (m := L143) (by decide +kernel) G143

private def L8 : List St := L9 ++ (L10 ++ (L66 ++ (L67 ++ (L78 ++ (L105 ++ (L140 ++ (L141 ++ (L142))))))))

private theorem G8 : Good 54 13 L8 :=
  good_append G9 (good_append G10 (good_append G66 (good_append G67 (good_append G78 (good_append G105 (good_append G140 (good_append G141 (G142))))))))

private def L7 : List St := [⟨363986454970368,361008402471049,[73,191,1951,1531,1123],[],1⟩]

set_option maxRecDepth 100000 in
private theorem G7 : Good 56 11 L7 :=
  of_expand 2 (m := L8) (by decide +kernel) G8

private def L5 : List St := L6 ++ (L7)

private theorem G5 : Good 56 11 L5 :=
  good_append G6 (G7)

private def L4 : List St := [⟨108288,107623,[61,73,191,383,281],[],1⟩]

set_option maxRecDepth 100000 in
private theorem G4 : Good 58 9 L4 :=
  of_expand 2 (m := L5) (by decide +kernel) G5

private def L153 : List St := [⟨52844544,52412401,[73,191,487,383,281],[],1⟩,
  ⟨432902504448,429309976591,[73,191,487,383,281,8191],[],1⟩,
  ⟨324676878336,321969379343,[73,191,487,383,281,6143],[],0⟩,
  ⟨2659752987328512,2637251186198513,[73,191,487,383,281,8191,6143],[],0⟩,
  ⟨308823515136,306245659043,[73,191,383,281,5843],[],0⟩,
  ⟨2529882235994112,2508458193221213,[73,191,383,281,8191,5843],[],0⟩,
  ⟨242239389696,240206033783,[73,487,383,281,4583],[],0⟩,
  ⟨1984425080389632,1967527622716553,[73,487,383,281,8191,4583],[],0⟩,
  ⟨178191802368,176682203771,[73,191,487,383,3371],[],0⟩,
  ⟨1459747244998656,1447203931088261,[73,191,487,383,3371,8191],[],0⟩,
  ⟨121436762112,120391285097,[73,191,487,281,2297],[],0⟩,
  ⟨994809955221504,986125016229527,[73,191,487,281,2297,8191],[],0⟩,
  ⟨80957841408,80243385931,[73,191,487,281,1531],[],1⟩]

set_option maxRecDepth 100000 in
private theorem G153 : Good 54 13 L153 :=
  of_all (by decide +kernel)

private def L158 : List St := [⟨663206636814336,657273574160821,[73,191,487,281,1531,8191],[],1⟩,
  ⟨35781324469407055872,35460566599550453771,[73,191,487,1531,8191,53951],[],0⟩,
  ⟨32491819550807949312,32200489671712781611,[73,191,487,281,8191,48991],[],1⟩,
  ⟨1752998648405190481281024,1737248618278576280695061,[73,191,487,8191,53951,48991],[],0⟩,
  ⟨31006236684343836672,30728196865592542571,[73,191,281,1531,8191,46751],[],0⟩,
  ⟨1519057547639373246234624,1505405092642244253095861,[73,191,281,8191,48991,46751],[],0⟩,
  ⟨24321113785255329792,24102879238051466891,[73,487,281,1531,8191,36671],[],0⟩,
  ⟨1191540006567229117169664,1180824156751379414456981,[73,487,281,8191,48991,36671],[],0⟩,
  ⟨18591008443179466752,18424035557301973451,[191,487,281,1531,8191,28031],[],0⟩,
  ⟨910810685648248435113984,902611925987780981337941,[191,487,281,8191,28031,48991],[],0⟩]

set_option maxRecDepth 100000 in
private theorem G158 : Good 51 16 L158 :=
  of_all (by decide +kernel)

private def L161 : List St := [⟨12184432331552980992,12074772830908442591,[73,191,487,281,8191,18371],[],0⟩,
  ⟨1597037914561312324583424,1582652549720000478844961,[73,191,487,281,8191,18371,131071],[],0⟩,
  ⟨999757041668585196355584,990747185548868623034141,[191,487,8191,18371,82051],[],0⟩,
  ⟨131040154965584798856719106048,129858224357075759289707895011,[191,487,8191,18371,131071,82051],[],0⟩,
  ⟨895360825451839255216128,887290531933645086914453,[73,191,487,281,8191,73483],[],0⟩]

set_option maxRecDepth 100000 in
private theorem G161 : Good 50 17 L161 :=
  of_all (by decide +kernel)

private def L164 : List St := [⟨117356734113623474859688329216,116298057311074795186964269163,[73,191,487,281,8191,131071,73483],[],0⟩,
  ⟨30760608291990076242422627347464192,30483000099863125641250391554583093,[73,191,487,281,131071,73483,262111],[],0⟩,
  ⟨26180879099940033759498149988139008,25944584711355742833874297914766181,[487,281,8191,131071,73483,223087],[],0⟩,
  ⟨6862322582643482128769579089691091664896,6800361043278165109929626100737278468091,[487,281,131071,73483,262111,223087],[],0⟩]

set_option maxRecDepth 100000 in
private theorem G164 : Good 49 18 L164 :=
  of_all (by decide +kernel)

private def L165 : List St := [⟨17545301176923163985422843971108864,17386908462177615104836719132675989,[191,487,281,8191,131071,73483,149503],[],0⟩,
  ⟨4598833982085684358547152478955286560768,4557299963929836872743857288584836152779,[191,487,281,131071,73483,262111,149503],[],0⟩]

set_option maxRecDepth 100000 in
private theorem G165 : Good 49 18 L165 :=
  of_all (by decide +kernel)

private def L163 : List St := L164 ++ (L165)

private theorem G163 : Good 49 18 L163 :=
  good_append G164 (G165)

private def L162 : List St := [⟨117356734113623474859688329216,116298057311074795186964269163,[73,191,487,281,8191,131071,73483],[],0⟩]

set_option maxRecDepth 100000 in
private theorem G162 : Good 50 17 L162 :=
  of_expand 1 (m := L163) (by decide +kernel) G163

private def L166 : List St := [⟨73466146449974314568993734656,72803075435687513026417783103,[191,487,8191,82051,73483],[],0⟩,
  ⟨9629354747491033359187146788831232,9542371900430998019885605249093313,[191,487,8191,131071,82051,73483],[],0⟩]

set_option maxRecDepth 100000 in
private theorem G166 : Good 50 17 L166 :=
  of_all (by decide +kernel)

private def L160 : List St := L161 ++ (L162 ++ (L166))

private theorem G160 : Good 50 17 L160 :=
  good_append G161 (good_append G162 (G166))

private def L159 : List St := [⟨12184432331552980992,12074772830908442591,[73,191,487,281,8191,18371],[],0⟩]

set_option maxRecDepth 100000 in
private theorem G159 : Good 51 16 L159 :=
  of_expand 1 (m := L160) (by decide +kernel) G160

private def L157 : List St := L158 ++ (L159)

private theorem G157 : Good 51 16 L157 :=
  good_append G158 (G159)

private def L156 : List St := [⟨663206636814336,657273574160821,[73,191,487,281,1531,8191],[],1⟩]

set_option maxRecDepth 100000 in
private theorem G156 : Good 53 14 L156 :=
  of_expand 2 (m := L157) (by decide +kernel) G157

private def L169 : List St := [⟨10864651124292452352,10766798418328408801,[73,191,487,281,1531,16381],[],1⟩,
  ⟨1424051552163260314681344,1411215035488722869955871,[73,191,487,281,1531,16381,131071],[],1⟩,
  ⟨1337199531075666450579456,1325145248932605570000677,[191,487,1531,16381,123077],[],0⟩,
  ⟨175269416937149753010350456832,173688112922845544665558735067,[191,487,1531,16381,131071,123077],[],0⟩,
  ⟨1172339314915652778590208,1161769849732890294854303,[73,191,487,1531,16381,107903],[],0⟩]

set_option maxRecDepth 100000 in
private theorem G169 : Good 50 17 L169 :=
  of_all (by decide +kernel)

private def L170 : List St := [⟨153660858684624440995375742976,152274335974339663836848348513,[73,191,487,1531,16381,131071,107903],[],0⟩,
  ⟨1015888338725841464721408,1006727952508961208119903,[73,191,281,1531,16381,93503],[],0⟩,
  ⟨133154516333473492463964389376,131952839463302054509483806113,[73,191,281,1531,16381,131071,93503],[],0⟩,
  ⟨891466354050444300386304,883426577022264270530851,[191,487,1531,16381,82051],[],1⟩]

set_option maxRecDepth 100000 in
private theorem G170 : Good 50 17 L170 :=
  of_all (by decide +kernel)

private def L171 : List St := [⟨116846277958099835340233637888,115791604876885200202749171421,[191,487,1531,16381,131071,82051],[],1⟩,
  ⟨83355669969132743863320969216,82603035231312776087446161053,[191,1531,16381,93503,82051],[],0⟩,
  ⟨586169657457826389295104,580879541467235983222751,[73,191,487,1531,16381,53951],[],0⟩]

set_option maxRecDepth 100000 in
private theorem G171 : Good 50 17 L171 :=
  of_all (by decide +kernel)

private def L172 : List St := [⟨76830429342312220497687871488,76136462379652087556989196321,[73,191,487,1531,16381,53951,131071],[],0⟩,
  ⟨532280987881335825629184,527476221312327075569791,[73,191,487,281,16381,48991],[],1⟩,
  ⟨507944169362920732360704,503358592855271439855551,[73,191,281,1531,16381,46751],[],0⟩]

set_option maxRecDepth 100000 in
private theorem G172 : Good 50 17 L172 :=
  of_all (by decide +kernel)

private def L168 : List St := L169 ++ (L170 ++ (L171 ++ (L172)))

private theorem G168 : Good 50 17 L168 :=
  good_append G169 (good_append G170 (good_append G171 (G172)))

private def L167 : List St := [⟨10864651124292452352,10766798418328408801,[73,191,487,281,1531,16381],[],1⟩]

set_option maxRecDepth 100000 in
private theorem G167 : Good 53 14 L167 :=
  of_expand 3 (m := L168) (by decide +kernel) G168

private def L175 : List St := [⟨10335412228114612224,10242294106148073643,[73,191,281,1531,8191,15583],[],1⟩]

set_option maxRecDepth 100000 in
private theorem G175 : Good 50 17 L175 :=
  of_all (by decide +kernel)

private def L178 : List St := [⟨1354683151563438453424128,1342467730786934160461653,[73,191,281,1531,8191,15583,131071],[],1⟩,
  ⟨355078710222595979903905038336,351875559384294099732764329483,[73,191,281,1531,15583,131071,262111],[],1⟩,
  ⟨302213554915984357697481867264,299487098658064781054908782811,[281,1531,8191,15583,131071,223087],[],1⟩,
  ⟨79213799306138491964802367192301568,78498862916364017827083195971374021,[281,1531,15583,131071,262111,223087],[],1⟩,
  ⟨266309032666946984927928778752,263906333921287878066033131699,[73,191,281,1531,15583,131071,196583],[],0⟩,
  ⟨59410349479603868973601775394226176,58874072315498348854117133251334813,[281,1531,15583,131071,223087,196583],[],0⟩,
  ⟨265474547845583906840619515904,263079373799123126623188753451,[73,191,281,8191,15583,131071,195967],[],1⟩,
  ⟨69584064684901688989808462552629248,68955997745861961842330627355795061,[73,191,281,15583,131071,262111,195967],[],1⟩]

set_option maxRecDepth 100000 in
private theorem G178 : Good 49 18 L178 :=
  of_all (by decide +kernel)

private def L179 : List St := [⟨59224185929775622609260126563991552,58689588262724980948987309441123237,[281,8191,15583,131071,223087,195967],[],1⟩,
  ⟨15523369822425347993358390293940953677824,15383186669131107481520012664922252773307,[281,15583,131071,262111,223087,195967],[],1⟩,
  ⟨52188048513676266742356346914471936,51716932539553021600966314719657933,[73,191,281,15583,131071,196583,195967],[],0⟩,
  ⟨11642527366819010995018792720455715258368,11537375329451264929894772251864329299171,[281,15583,131071,223087,196583,195967],[],0⟩,
  ⟨202530549891340302540720832512,200702953155839017791498508459,[191,281,1531,8191,15583,131071,149503],[],1⟩]

set_option maxRecDepth 100000 in
private theorem G179 : Good 49 18 L179 :=
  of_all (by decide +kernel)

private def L182 : List St := [⟨53085687493118989379553418851385344,52606451754630120792347465550696949,[191,281,1531,15583,131071,262111,149503],[],1⟩,
  ⟨27832188924392368703827302862755119235072,27580878771079762139857475671178251300363,[191,281,1531,15583,131071,262111,149503,524287],[],1⟩,
  ⟨27828685269017822850528252337110927802368,27577406745263956551885180738451905301729,[191,281,1531,15583,131071,149503,524221],[],1⟩]

set_option maxRecDepth 100000 in
private theorem G182 : Good 48 19 L182 :=
  of_all (by decide +kernel)

private def L183 : List St := [⟨14590245742322816306657756361319214115647913984,14458475850254203988718225753820734074927592223,[191,281,1531,15583,131071,149503,524287,524221],[],1⟩,
  ⟨22793295467545514231920092345381622382592,22587474370530271074247854241106096901283,[1531,15583,131071,262111,149503,429367],[],1⟩]

set_option maxRecDepth 100000 in
private theorem G183 : Good 48 19 L183 :=
  of_all (by decide +kernel)

private def L184 : List St := [⟨11950251294088502565624921375575440035724394496,11842319175302204230704184756506792226082960221,[1531,15583,131071,262111,149503,524287,429367],[],1⟩,
  ⟨11948746936587644561685614649480644848647143424,11840828401993749232813284398126879223687475543,[1531,15583,131071,149503,524221,429367],[],1⟩]

set_option maxRecDepth 100000 in
private theorem G184 : Good 48 19 L184 :=
  of_all (by decide +kernel)

private def L181 : List St := L182 ++ (L183 ++ (L184))

private theorem G181 : Good 48 19 L181 :=
  good_append G182 (good_append G183 (G184))

private def L180 : List St := [⟨53085687493118989379553418851385344,52606451754630120792347465550696949,[191,281,1531,15583,131071,262111,149503],[],1⟩]

set_option maxRecDepth 100000 in
private theorem G180 : Good 49 18 L180 :=
  of_expand 1 (m := L181) (by decide +kernel) G181

private def L185 : List St := [⟨39814265619839242034665064138539008,39454788640234301634506151288395597,[191,281,1531,15583,131071,196583,149503],[],0⟩,
  ⟨39689506801106176408299980105711616,39331155621090304799546588207184853,[191,281,8191,15583,131071,195967,149503],[],1⟩,
  ⟨10403096006651542110732324385468283092992,10309128530999600881313955781573429004683,[191,281,15583,131071,262111,195967,149503],[],1⟩]

set_option maxRecDepth 100000 in
private theorem G185 : Good 49 18 L185 :=
  of_all (by decide +kernel)

private def L177 : List St := L178 ++ (L179 ++ (L180 ++ (L185)))

private theorem G177 : Good 49 18 L177 :=
  good_append G178 (good_append G179 (good_append G180 (G185)))

private def L176 : List St := [⟨1354683151563438453424128,1342467730786934160461653,[73,191,281,1531,8191,15583,131071],[],1⟩]

set_option maxRecDepth 100000 in
private theorem G176 : Good 50 17 L176 :=
  of_expand 1 (m := L177) (by decide +kernel) G177

private def L186 : List St := [⟨1272061866211890243305472,1260590831702386459759511,[191,1531,8191,15583,123077],[],0⟩,
  ⟨166731692928124877970534825984,165226900902063495667138866281,[191,1531,8191,15583,131071,123077],[],0⟩,
  ⟨1115232321062479117418496,1105174260935695590300629,[73,191,1531,8191,15583,107903],[],0⟩]

set_option maxRecDepth 100000 in
private theorem G186 : Good 50 17 L186 :=
  of_all (by decide +kernel)

private def L189 : List St := [⟨146175730786301262878277107712,144856295555102556716293743659,[73,191,1531,8191,15583,131071,107903],[],0⟩]

set_option maxRecDepth 100000 in
private theorem G189 : Good 49 18 L189 :=
  of_all (by decide +kernel)

private def L190 : List St := [⟨38314413147858996615550969256607744,37968428484243486243464469444204149,[73,191,1531,15583,131071,107903,262111],[],0⟩,
  ⟨32610051429654376132989083405254656,32315556406501164070167822391655333,[1531,8191,15583,131071,107903,223087],[],0⟩,
  ⟨28645765610729885883730208244105216,28387053671046782732021936063623253,[73,191,8191,15583,131071,107903,195967],[],0⟩,
  ⟨21853856455475184005353940711374848,21656450754374497536756063558251477,[191,1531,8191,15583,131071,107903,149503],[],0⟩]

set_option maxRecDepth 100000 in
private theorem G190 : Good 49 18 L190 :=
  of_all (by decide +kernel)

private def L188 : List St := L189 ++ (L190)

private theorem G188 : Good 49 18 L188 :=
  good_append G189 (G190)

private def L187 : List St := [⟨146175730786301262878277107712,144856295555102556716293743659,[73,191,1531,8191,15583,131071,107903],[],0⟩]

set_option maxRecDepth 100000 in
private theorem G187 : Good 50 17 L187 :=
  of_expand 1 (m := L188) (by decide +kernel) G188

private def L191 : List St := [⟨966340372504260013719552,957623772042526441399571,[73,191,281,1531,8191,93497],[],0⟩]

set_option maxRecDepth 100000 in
private theorem G191 : Good 50 17 L191 :=
  of_all (by decide +kernel)

private def L192 : List St := [⟨126660165304878368518249119744,125516705425385983200683170541,[73,191,281,1531,8191,131071,93497],[],0⟩]

set_option maxRecDepth 100000 in
private theorem G192 : Good 50 17 L192 :=
  of_all (by decide +kernel)

private def L193 : List St := [⟨848041244141260162203648,840390473703555590481793,[191,1531,8191,15583,82051],[],1⟩]

set_option maxRecDepth 100000 in
private theorem G193 : Good 50 17 L193 :=
  of_all (by decide +kernel)

private def L196 : List St := [⟨111154461952083251980356550656,110150819778798734800039090303,[191,1531,8191,15583,131071,82051],[],1⟩]

set_option maxRecDepth 100000 in
private theorem G196 : Good 48 19 L196 :=
  of_all (by decide +kernel)

private def L199 : List St := [⟨58276950547933824014277175230332928,57750642849367052272108094537688961,[191,1531,8191,15583,131071,82051,524287],[],1⟩,
  ⟨61107695143849161581946674739971119644672,60555764824489358102121201013668126902653,[191,1531,8191,15583,131071,82051,1048573],[],1⟩,
  ⟨61100352248080121920120875815892097695744,60548488243490337853534915393756378093567,[191,1531,15583,131071,82051,524287,1048447],[],1⟩,
  ⟨64068240758178365762268827237773240449217069056,63489509962941394034094666839177306646705829891,[191,1531,15583,131071,82051,1048573,1048447],[],1⟩,
  ⟨57380184832902218330345478057888564903936,56861918206558142704692623070848465579171,[191,1531,8191,15583,131071,524287,984611],[],0⟩,
  ⟨60167369930975610683523679309072444055579787264,59623872159605291370287657851268788097748072983,[191,1531,8191,15583,131071,1048573,984611],[],0⟩,
  ⟨60160140027686665004014055778837150096401891328,59616707557911265044306866580761861191085097437,[191,1531,15583,131071,524287,1048447,984611],[],0⟩,
  ⟨45830858773312693087196027470741185232896,45416895806670580285406240895369267288191,[191,1531,8191,15583,131071,82051,524287,786431],[],0⟩,
  ⟨48057046907367583841213487309104967564398690304,47622930686687990381609278234380038708180301443,[191,1531,8191,15583,131071,82051,1048573,786431],[],0⟩,
  ⟨48051272219162146441884500609643654175059345408,47617208157816349888493317048027222180501989377,[191,1531,15583,131071,82051,524287,1048447,786431],[],0⟩]

set_option maxRecDepth 100000 in
private theorem G199 : Good 47 20 L199 :=
  of_all (by decide +kernel)

private def L200 : List St := [⟨38253456555268145553563652038592376602624,37907926220824478680777658011200797823127,[191,1531,8191,15583,131071,524287,656407],[],1⟩]

set_option maxRecDepth 100000 in
private theorem G200 : Good 47 20 L200 :=
  of_all (by decide +kernel)

private def L198 : List St := L199 ++ (L200)

private theorem G198 : Good 47 20 L198 :=
  good_append G199 (G200)

private def L197 : List St := [⟨58276950547933824014277175230332928,57750642849367052272108094537688961,[191,1531,8191,15583,131071,82051,524287],[],1⟩]

set_option maxRecDepth 100000 in
private theorem G197 : Good 48 19 L197 :=
  of_expand 1 (m := L198) (by decide +kernel) G198

private def L201 : List St := [⟨29134918331184445343075216205545472,28871741523040715177173045998409633,[191,1531,15583,131071,82051,262111],[],1⟩]

set_option maxRecDepth 100000 in
private theorem G201 : Good 48 19 L201 :=
  of_all (by decide +kernel)

private def L195 : List St := L196 ++ (L197 ++ (L201))

private theorem G195 : Good 48 19 L195 :=
  good_append G196 (good_append G197 (G201))

private def L194 : List St := [⟨111154461952083251980356550656,110150819778798734800039090303,[191,1531,8191,15583,131071,82051],[],1⟩]

set_option maxRecDepth 100000 in
private theorem G194 : Good 50 17 L194 :=
  of_expand 2 (m := L195) (by decide +kernel) G195

private def L202 : List St := [⟨79290160244719542645716680704,78573988119861337043276200121,[191,1531,8191,93497,82051],[],0⟩,
  ⟨557616160531239558709248,552582009320794721113493,[73,191,1531,8191,15583,53951],[],0⟩]

set_option maxRecDepth 100000 in
private theorem G202 : Good 50 17 L202 :=
  of_all (by decide +kernel)

private def L203 : List St := [⟨506352515879791082078208,501780230554300275844213,[73,191,281,8191,15583,48991],[],1⟩]

set_option maxRecDepth 100000 in
private theorem G203 : Good 50 17 L203 :=
  of_all (by decide +kernel)

private def L174 : List St := L175 ++ (L176 ++ (L186 ++ (L187 ++ (L191 ++ (L192 ++ (L193 ++ (L194 ++ (L202 ++ (L203)))))))))

private theorem G174 : Good 50 17 L174 :=
  good_append G175 (good_append G176 (good_append G186 (good_append G187 (good_append G191 (good_append G192 (good_append G193 (good_append G194 (good_append G202 (G203)))))))))

private def L173 : List St := [⟨10335412228114612224,10242294106148073643,[73,191,281,1531,8191,15583],[],1⟩]

set_option maxRecDepth 100000 in
private theorem G173 : Good 53 14 L173 :=
  of_expand 3 (m := L174) (by decide +kernel) G174

private def L206 : List St := [⟨8945331117351763968,8864648694706992827,[73,191,487,1531,8191,13487],[],0⟩,
  ⟨2344678629831305557180416,2323521934018344596877797,[73,191,487,1531,13487,262111],[],0⟩,
  ⟨1995596028307770320093184,1977587883356098908796949,[487,1531,8191,13487,223087],[],0⟩,
  ⟨523069666171806294140264644608,518347537694350441083677099339,[487,1531,13487,262111,223087],[],0⟩,
  ⟨1752998648405190481281024,1737178610755645263328709,[73,191,487,8191,13487,195967],[],0⟩,
  ⟨459481981730781287429531762688,455333622843772935616351244699,[73,191,487,13487,262111,195967],[],0⟩,
  ⟨391072962475417134088021082112,387541964737644634860211704683,[487,8191,13487,223087,195967],[],0⟩,
  ⟨102504916340356535850079381874540544,101579011919348772887844950126165813,[487,13487,262111,223087,195967],[],0⟩,
  ⟨1337362783368558120271872,1325291573804779548614981,[191,487,1531,8191,13487,149503],[],0⟩,
  ⟨350538833874299506020700913664,347373499701544572267021284891,[191,487,1531,13487,262111,149503],[],0⟩,
  ⟨262080309931169597713438212096,259713413843801233803431981627,[191,487,8191,13487,195967,149503],[],0⟩,
  ⟨1172482440213530406813696,1161898369063940256827717,[73,191,487,1531,8191,13487,131071],[],0⟩]

set_option maxRecDepth 100000 in
private theorem G206 : Good 49 18 L206 :=
  of_all (by decide +kernel)

private def L207 : List St := [⟨307321717369248881990751485952,304546343413718444657369730587,[73,191,487,1531,13487,131071,262111],[],0⟩,
  ⟨261566762622356071395253813248,259204421459367240074924902379,[487,1531,8191,13487,131071,223087],[],0⟩,
  ⟨229769038843765126762466377728,227693737690353180309757217339,[73,191,487,8191,13487,131071,195967],[],0⟩]

set_option maxRecDepth 100000 in
private theorem G207 : Good 49 18 L207 :=
  of_all (by decide +kernel)

private def L205 : List St := L206 ++ (L207)

private theorem G205 : Good 49 18 L205 :=
  good_append G206 (G207)

private def L204 : List St := [⟨8945331117351763968,8864648694706992827,[73,191,487,1531,8191,13487],[],0⟩]

set_option maxRecDepth 100000 in
private theorem G204 : Good 53 14 L204 :=
  of_expand 4 (m := L205) (by decide +kernel) G205

private def L155 : List St := L156 ++ (L167 ++ (L173 ++ (L204)))

private theorem G155 : Good 53 14 L155 :=
  good_append G156 (good_append G167 (good_append G173 (G204)))

private def L154 : List St := [⟨663206636814336,657273574160821,[73,191,487,281,1531,8191],[],1⟩]

set_option maxRecDepth 100000 in
private theorem G154 : Good 54 13 L154 :=
  of_expand 1 (m := L155) (by decide +kernel) G155

private def L208 : List St := [⟨497404977610752,492935119774133,[73,191,487,281,1531,6143],[],0⟩,
  ⟨473117625188352,468862103994833,[73,191,281,1531,5843],[],0⟩]

set_option maxRecDepth 100000 in
private theorem G208 : Good 54 13 L208 :=
  of_all (by decide +kernel)

private def L152 : List St := L153 ++ (L154 ++ (L208))

private theorem G152 : Good 54 13 L152 :=
  good_append G153 (good_append G154 (G208))

private def L151 : List St := [⟨52844544,52412401,[73,191,487,383,281],[],1⟩]

set_option maxRecDepth 100000 in
private theorem G151 : Good 58 9 L151 :=
  of_expand 4 (m := L152) (by decide +kernel) G152

private def L2 : List St := L3 ++ (L4 ++ (L151))

private theorem G2 : Good 58 9 L2 :=
  good_append G3 (good_append G4 (G151))

private def L1 : List St := [⟨1,1,[47,61,73,191],[],3⟩]

set_option maxRecDepth 100000 in
private theorem G1 : Good 60 7 L1 :=
  of_expand 2 (m := L2) (by decide +kernel) G2

private theorem all_killed : go tn td ln ld 60 7 root = true :=
  G1 root (by simp [L1, root])

end OMA.P04

namespace OMA.P04
open Finset

private lemma not_sq (W : Finset ℕ) (hW : ∀ p ∈ W, p.Prime) (m s : ℕ) (hs : s.Prime)
    (cop : Nat.Coprime (s*s) m) (h : s*s ∣ m * ∏ p ∈ W, p) : False := by
  have h1 : s*s ∣ ∏ p ∈ W, p := cop.dvd_of_dvd_mul_left h
  have h2 : s ∣ ∏ p ∈ W, p := dvd_trans (dvd_mul_right s s) h1
  obtain ⟨p, pW, sp⟩ := hs.prime.exists_mem_finset_dvd h2
  have e : s = p := (Nat.prime_dvd_prime_iff_eq hs (hW p pW)).mp sp
  subst e
  rw [← Finset.mul_prod_erase W (fun p => p) pW] at h1
  have h3 : s ∣ ∏ p ∈ W.erase s, p := Nat.dvd_of_mul_dvd_mul_left hs.pos h1
  obtain ⟨q, qW, sq⟩ := hs.prime.exists_mem_finset_dvd h3
  have e : s = q := (Nat.prime_dvd_prime_iff_eq hs (hW q (mem_of_mem_erase qW))).mp sq
  exact (ne_of_mem_erase qW) e.symm

private lemma ratio_bounds {X Y T D N M : ℕ} (hX : 1 ≤ X) (hXY : X ≤ Y) (hT : 0 < T)
    (hN : 0 < N) (eq : M*D*(Y+1) = T*Y*N) :
    T*(X-1)*N < M*(D*X) ∧ M*D < T*N := by
  have Y1 : 0 < Y+1 := Nat.succ_pos _
  constructor
  · apply Nat.lt_of_mul_lt_mul_right (a := Y+1)
    have r : M*(D*X)*(Y+1) = (T*N)*(Y*X) := by
      calc M*(D*X)*(Y+1) = (M*D*(Y+1))*X := by ring
        _ = (T*N)*(Y*X) := by rw [eq]; ring
    have l : T*(X-1)*N*(Y+1) = (T*N)*((X-1)*(Y+1)) := by ring
    rw [r, l]
    apply Nat.mul_lt_mul_of_pos_left _ (Nat.mul_pos hT hN)
    obtain ⟨x, rfl⟩ : ∃ x, X = x+1 := ⟨X-1, by omega⟩
    rw [Nat.add_sub_cancel]
    have a : x*(Y+1) = Y*x + x := by ring
    have b : Y*(x+1) = Y*x + Y := by ring
    omega
  · apply Nat.lt_of_mul_lt_mul_right (a := Y+1)
    rw [eq]
    have l : T*Y*N = (T*N)*Y := by ring
    rw [l]
    exact Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self Y) (Nat.mul_pos hT hN)

end OMA.P04

open Finset OMA.P04 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1.H3 := by
  intro a R ha pr bal free budget quota triple
  classical
  set U := R.filter (fun r => ¬ r ≤ 191) with hU
  have split : R = {61,73,191} ∪ U := by
    rw [← triple, hU]
    exact (Finset.filter_union_filter_not_eq (fun r => r ≤ 191) R).symm
  have dj : Disjoint ({61,73,191} : Finset ℕ) U := by
    rw [← triple, hU]
    exact Finset.disjoint_filter_filter_not R R (fun r => r ≤ 191)
  have inR : ∀ u ∈ U, u ∈ R := fun u hu => (mem_filter.mp hu).1
  have big : ∀ u ∈ U, 191 < u := fun u hu => by
    have := (mem_filter.mp hu).2; omega
  have prime : ∀ u ∈ U, u.Prime := fun u hu => (pr u (inR u hu)).2.1
  have odd : ∀ u ∈ U, 2 ∣ u+1 := by
    intro u hu
    have := Nat.odd_iff.mp ((prime u hu).odd_of_ne_two (pr u (inR u hu)).2.2.1)
    omega
  have split_prod : ∀ f : ℕ → ℕ, ∏ r ∈ R, f r = (f 61 * f 73 * f 191) * ∏ u ∈ U, f u := by
    intro f
    conv_lhs => rw [split]
    rw [prod_union dj]
    congr 1
    rw [prod_insert (by decide), prod_insert (by decide), prod_singleton, mul_assoc]
  set M := ∏ u ∈ U, (u+1) with hM
  set N := ∏ u ∈ U, u with hN
  have Npos : 0 < N := prod_pos (fun u hu => by have := big u hu; omega)
  rw [split_prod (fun r => r+1), split_prod (fun r => r), ← hM, ← hN] at bal
  -- the two sides in the form used below
  have eqn : M * td * (2^a+1) = tn * 2^a * N := by
    have l : M * td * (2^a+1) = (2^a+1)*2^27*(47+1)*((61+1)*(73+1)*(191+1) * M) := by
      unfold td; ring
    have r : tn * 2^a * N = 2^(a+1)*(3^5*257*37*31*47)*(61*73*191 * N) := by
      unfold tn; rw [pow_succ]; ring
    rw [l, r]; exact bal
  set W : Finset ℕ := {257,37,31,47,61,73,191} ∪ U with hW
  have Wdj : Disjoint ({257,37,31,47,61,73,191} : Finset ℕ) U := by
    rw [Finset.disjoint_left]
    intro x hx xU
    have b := big x xU
    have n := (pr x (inR x xU)).2.2.2
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact n (by decide)
    all_goals omega
  have Wprime : ∀ p ∈ W, p.Prime := by
    intro p hp
    rcases mem_union.mp hp with h | h
    · simp only [mem_insert, mem_singleton] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    · exact prime p h
  have Wprod : ∏ p ∈ W, p = 257*37*31*47*61*73*191*N := by
    rw [hW, prod_union Wdj, ← hN]
    congr 1
  set Z := (2^(a+1)*3^5) * ∏ p ∈ W, p with hZ
  have whole : (2^a+1)*2^27*(47+1)*((61+1)*(73+1)*(191+1) * M) = Z := by
    rw [bal, hZ, Wprod]; ring
  have nosq : ∀ s : ℕ, s.Prime → s ≠ 2 → s ≠ 3 → ¬ s*s ∣ Z := by
    intro s hs s2 s3 h
    have c2 : Nat.Coprime s 2 := (Nat.coprime_primes hs Nat.prime_two).mpr s2
    have c3 : Nat.Coprime s 3 := (Nat.coprime_primes hs Nat.prime_three).mpr s3
    have cs : Nat.Coprime s (2^(a+1)*3^5) :=
      Nat.Coprime.mul_right (c2.pow_right _) (c3.pow_right _)
    exact not_sq W Wprime _ s hs (Nat.Coprime.mul_left cs cs) h
  have MZ : M ∣ Z := by
    rw [← whole]
    exact (dvd_mul_left M _).mul_left _
  have res : ∀ u ∈ U, ∀ s : ℕ, s.Prime → s ≠ 2 → s ≠ 3 → s ∣ u+1 →
      s ∈ [47,61,73,191] ∨ s ∈ U := by
    intro u hu s hs s2 s3 sd
    have sM : s ∣ M := dvd_trans sd (by rw [hM]; exact dvd_prod_of_mem (fun u => u+1) hu)
    have sZ : s ∣ Z := dvd_trans sM MZ
    have sW : s ∈ W := by
      have c2 : Nat.Coprime s 2 := (Nat.coprime_primes hs Nat.prime_two).mpr s2
      have c3 : Nat.Coprime s 3 := (Nat.coprime_primes hs Nat.prime_three).mpr s3
      have cs : Nat.Coprime s (2^(a+1)*3^5) :=
        Nat.Coprime.mul_right (c2.pow_right _) (c3.pow_right _)
      have h := cs.dvd_of_dvd_mul_left sZ
      obtain ⟨p, pW, sp⟩ := hs.prime.exists_mem_finset_dvd h
      rwa [(Nat.prime_dvd_prime_iff_eq hs (Wprime p pW)).mp sp]
    rcases mem_union.mp sW with h | h
    swap
    · exact Or.inr h
    simp only [mem_insert, mem_singleton] at h
    rcases h with h | h | h | h | h | h | h
    · exact absurd (h ▸ sd) (free u (inR u hu)).2.2
    · exfalso
      apply nosq 37 (by norm_num) (by norm_num) (by norm_num)
      have d : 37 ∣ M := h ▸ sM
      rw [← whole]
      exact (mul_dvd_mul (show 37 ∣ (61+1)*(73+1)*(191+1) by norm_num) d).mul_left _
    · exfalso
      apply nosq 31 (by norm_num) (by norm_num) (by norm_num)
      have d : 31 ∣ M := h ▸ sM
      rw [← whole]
      exact (mul_dvd_mul (show 31 ∣ (61+1)*(73+1)*(191+1) by norm_num) d).mul_left _
    all_goals exact Or.inl (by simp [h])
  set A : ℕ → Finset ℕ := fun u => ((u+1).primeFactors.erase 2).erase 3 with hA
  set e : ℕ → ℕ := fun u => if 3 ∣ u+1 then 1 else 0 with he
  have memA : ∀ u s, s ∈ A u → s ≠ 3 ∧ s ≠ 2 ∧ s.Prime ∧ s ∣ u+1 := by
    intro u s hs
    obtain ⟨a3, h⟩ := mem_erase.mp hs
    obtain ⟨a2, h⟩ := mem_erase.mp h
    exact ⟨a3, a2, Nat.prime_of_mem_primeFactors h, Nat.dvd_of_mem_primeFactors h⟩
  have noself : ∀ u ∈ U, ∀ s ∈ A u, ¬ s*s ∣ M := by
    intro u _ s hs h
    obtain ⟨a3, a2, sp, _⟩ := memA u s hs
    exact nosq s sp a2 a3 (dvd_trans h MZ)
  have three_exp : ∀ u ∈ U, (u+1).factorization 3 = e u := by
    intro u hu
    by_cases h : 3 ∣ u+1
    · have pos : 0 < (u+1).factorization 3 :=
        Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero u) h
      have lt : ¬ 2 ≤ (u+1).factorization 3 := by
        intro two
        have : 3^2 ∣ u+1 :=
          (Nat.prime_three.pow_dvd_iff_le_factorization (Nat.succ_ne_zero u)).mpr two
        exact quota u (inR u hu) (by simpa using this)
      have : e u = 1 := by simp [he, h]
      omega
    · have : e u = 0 := by simp [he, h]
      rw [this]
      exact Nat.factorization_eq_zero_of_not_dvd h
  have V : Valid tn td ln ld root U A e := by
    have RB := ratio_bounds (X := 2^262) (Y := 2^a) (T := tn) (D := td) (N := N) (M := M)
      Nat.one_le_two_pow (Nat.pow_le_pow_right (by omega) ha)
      (by unfold tn; positivity) Npos eqn
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro u hu
      refine ⟨prime u hu, ?_⟩
      have f := free u (inR u hu)
      have q := quota u (inR u hu)
      have n := (pr u (inR u hu)).2.2.2
      simp only [mem_insert, mem_singleton, not_or] at n
      have m : ∀ d : ℕ, ¬ d ∣ u+1 → (u+1) % d ≠ 0 :=
        fun d h c => h (Nat.dvd_of_mod_eq_zero c)
      unfold adm
      simp only [Bool.and_eq_true, bne_iff_ne]
      exact ⟨⟨⟨⟨⟨⟨m 5 f.1, m 19 f.2.1⟩, m 257 f.2.2⟩, m 9 q⟩,
        by omega⟩, by omega⟩, by omega⟩
    · intro u hu
      have e1 : e u ≤ 1 := by simp only [he]; split <;> omega
      refine ⟨e1, (u+1).factorization 2, ?_, ?_⟩
      · exact Nat.prime_two.factorization_pos_of_dvd (Nat.succ_ne_zero u) (odd u hu)
      have n0 : u+1 ≠ 0 := Nat.succ_ne_zero u
      have full : ∏ p ∈ insert 2 (insert 3 (A u)), p^((u+1).factorization p) = u+1 := by
        have sub : (u+1).primeFactors ⊆ insert 2 (insert 3 (A u)) := by
          intro p hp
          by_cases p2 : p = 2
          · exact mem_insert.mpr (Or.inl p2)
          by_cases p3 : p = 3
          · exact mem_insert_of_mem (mem_insert.mpr (Or.inl p3))
          exact mem_insert_of_mem (mem_insert_of_mem
            (mem_erase.mpr ⟨p3, mem_erase.mpr ⟨p2, hp⟩⟩))
        rw [← prod_subset sub (fun p _ np => by
          have : (u+1).factorization p = 0 := by
            rw [← Finsupp.notMem_support_iff, Nat.support_factorization]; exact np
          rw [this, pow_zero])]
        conv_rhs => rw [← Nat.prod_factorization_pow_eq_self n0]
        rw [Finsupp.prod, Nat.support_factorization]
      have n3 : 3 ∉ A u := fun h => (memA u 3 h).1 rfl
      have n2 : 2 ∉ insert 3 (A u) := by
        intro h
        rcases mem_insert.mp h with h | h
        · omega
        · exact (memA u 2 h).2.1 rfl
      have ones : ∏ p ∈ A u, p^((u+1).factorization p) = ∏ s ∈ A u, s := by
        refine prod_congr rfl (fun s hs => ?_)
        obtain ⟨_, _, sp, sd⟩ := memA u s hs
        have pos : 0 < (u+1).factorization s := sp.factorization_pos_of_dvd n0 sd
        have lt : ¬ 2 ≤ (u+1).factorization s := by
          intro two
          have : s^2 ∣ u+1 := (sp.pow_dvd_iff_le_factorization n0).mpr two
          rw [sq] at this
          exact noself u hu s hs
            (dvd_trans this (by rw [hM]; exact dvd_prod_of_mem (fun u => u+1) hu))
        have : (u+1).factorization s = 1 := by omega
        rw [this, pow_one]
      rw [prod_insert n2, prod_insert n3, ones, three_exp u hu] at full
      conv_lhs => rw [← full]
      ring
    · intro u hu s hs
      obtain ⟨a3, a2, sp, sd⟩ := memA u s hs
      have cop : Nat.Coprime 2 s := (Nat.coprime_primes Nat.prime_two sp).mpr (Ne.symm a2)
      have two : 2*s ∣ u+1 := cop.mul_dvd_of_dvd_of_dvd (odd u hu) sd
      refine ⟨sp.two_le, Nat.le_of_dvd (Nat.succ_pos u) two, ?_⟩
      rcases res u hu s sp a2 a3 sd with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
    · intro u hu v hv ne
      rw [Finset.disjoint_left]
      intro s su sv
      have d1 := (memA u s su).2.2.2
      have d2 := (memA v s sv).2.2.2
      have both : (u+1)*(v+1) ∣ M := by
        have : ∏ x ∈ {u,v}, (x+1) ∣ M := by
          rw [hM]
          exact prod_dvd_prod_of_subset _ _ _
            (by
              intro x hx
              rcases mem_insert.mp hx with h | h
              · exact h ▸ hu
              · exact (mem_singleton.mp h) ▸ hv)
        rwa [prod_pair ne] at this
      exact noself u hu s su (dvd_trans (mul_dvd_mul d1 d2) both)
    · show ∑ u ∈ U, e u ≤ 3
      have total : ∑ r ∈ R, (r+1).factorization 3 =
          ((61+1 : ℕ).factorization 3 + (73+1 : ℕ).factorization 3 +
            (191+1 : ℕ).factorization 3) + ∑ u ∈ U, (u+1).factorization 3 := by
        conv_lhs => rw [split]
        rw [sum_union dj]
        congr 1
        rw [sum_insert (by decide), sum_insert (by decide), sum_singleton, add_assoc]
      have f192 : 0 < (191+1 : ℕ).factorization 3 :=
        Nat.prime_three.factorization_pos_of_dvd (by norm_num) (by norm_num)
      have f48 : 0 < (47+1 : ℕ).factorization 3 :=
        Nat.prime_three.factorization_pos_of_dvd (by norm_num) (by norm_num)
      have same : ∑ u ∈ U, (u+1).factorization 3 = ∑ u ∈ U, e u :=
        sum_congr rfl three_exp
      rw [total, same] at budget
      omega
    · show ln * 1 * N < 1 * M * ld
      have h := RB.1
      unfold ln ld
      rw [mul_one, one_mul]
      exact h
    · show 1 * M * td < tn * 1 * N
      rw [one_mul, mul_one]
      exact RB.2
  have I : Inv 7 root U := by
    refine ⟨le_rfl, fun u hu => ?_, by simp [root], ?_, by decide⟩
    · have := big u hu
      exact ⟨by norm_num; omega, this⟩
    · intro r hr
      simp only [root, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
      refine ⟨by omega, fun h => ?_⟩
      have b := big r h
      omega
  exact go_sound tn td ln ld 60 7 root U A e all_killed V I

