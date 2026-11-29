import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.ModEq
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring



/-!
The path extraction follows the checked SingleThreeCore proof by @ryansolves.
Here each supplier chooses only its least simple odd child, as in the
Graham path bound used in notes #24494 and #229823.
-/

namespace E1052ThickPaths

open scoped BigOperators

def LeastChild (P : Finset ℕ) (c q : ℕ) : Prop :=
  c ∣ q + 1 ∧ ∀ r ∈ P, r ∣ q + 1 → c ≤ r

def Terminal (P : Finset ℕ) (q : ℕ) : Prop :=
  ∀ r ∈ P, ¬ r ∣ q + 1

def pathAbundance (r : ℕ) (xs : List ℕ) : ℚ :=
  ((r::xs).map (fun q : ℕ => 1+1/(q:ℚ))).prod

theorem even_multiplier {c q : ℕ} (hc : c.Prime) (hc2 : c ≠ 2)
    (hq : q.Prime) (hq2 : q ≠ 2) (hd : c ∣ q + 1) :
    ∃ m : ℕ, 2 ≤ m ∧ Even m ∧ q + 1 = m*c := by
  obtain ⟨m,hm⟩ := hd
  have hqc : (q + 1) % 2 = 0 := by
    have := Nat.odd_iff.mp (hq.odd_of_ne_two hq2)
    omega
  rw [hm,Nat.mul_mod,Nat.odd_iff.mp (hc.odd_of_ne_two hc2),
    Nat.one_mul,Nat.mod_mod] at hqc
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp at hm
  exact ⟨m, by omega, Nat.even_iff.mpr hqc, hm.trans (Nat.mul_comm _ _)⟩

theorem child_growth {P : Finset ℕ} (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    {c q : ℕ} (hc : c ∈ P) (hq : q ∈ P) (hd : c ∣ q + 1) :
    2*c ≤ q+1 := by
  obtain ⟨m,hm,_,he⟩ := even_multiplier (hP _ hc).1 (hP _ hc).2
    (hP _ hq).1 (hP _ hq).2 hd
  rw [he]
  exact Nat.mul_le_mul_right c hm

private theorem least_child_exists {P : Finset ℕ} {q : ℕ}
    (h : ¬ Terminal P q) : ∃ c ∈ P, LeastChild P c q := by
  classical
  have hne : (P.filter (fun c => c ∣ q + 1)).Nonempty := by
    unfold Terminal at h
    push Not at h
    obtain ⟨c,hc,hd⟩ := h
    exact ⟨c,Finset.mem_filter.mpr ⟨hc,hd⟩⟩
  let c := (P.filter (fun c => c ∣ q+1)).min' hne
  obtain ⟨hc,hd⟩ := Finset.mem_filter.mp (Finset.min'_mem _ hne)
  exact ⟨c,hc,hd,fun r hr hrd => Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hr,hrd⟩)⟩

/-- Follow the unique selected-child suppliers upward inside a finite set. -/
private theorem extract_path {P T : Finset ℕ} (hTP : T ⊆ P)
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (hUnique : ∀ r ∈ P, ∀ u ∈ P, ∀ v ∈ P, r ∣ u+1 → r ∣ v+1 → u=v)
    (r : ℕ) (hr : r ∈ T) :
    ∃ xs : List ℕ, List.IsChain (LeastChild P) (r::xs) ∧ (r::xs).Nodup ∧
      (∀ v ∈ r::xs, v ∈ T ∧ r ≤ v) ∧
      (∀ v ∈ r::xs, ∀ q ∈ T, LeastChild P v q → q ∈ r::xs) := by
  classical
  by_cases hex : ∃ s ∈ T, LeastChild P r s
  · obtain ⟨s,hs,hedge⟩ := hex
    have hg := child_growth hP (hTP hr) (hTP hs) hedge.1
    have hr2 := (hP _ (hTP hr)).1.two_le
    have hrs : r < s := by omega
    obtain ⟨xs,hchain,hnd,hin,hsafe⟩ := extract_path hTP hP hUnique s hs
    refine ⟨s::xs,.cons_cons hedge hchain, List.nodup_cons.mpr
      ⟨fun h => (Nat.not_le_of_gt hrs) (hin r h).2,hnd⟩,?_ ,?_⟩
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact ⟨hr,le_rfl⟩
      · exact ⟨(hin v hv).1,hrs.le.trans (hin v hv).2⟩
    · intro v hv q hq he
      rcases List.mem_cons.mp hv with heq | hv
      · subst v
        have hqs : q = s :=
          hUnique r (hTP hr) q (hTP hq) s (hTP hs) he.1 hedge.1
        simp [hqs]
      · exact List.mem_cons_of_mem _ (hsafe v hv q hq he)
  · refine ⟨[],.singleton _,by simp,?_ ,?_⟩
    · simpa using hr
    · intro v hv q hq he
      have eq : v = r := by simpa using hv
      exact (hex ⟨q,hq,eq ▸ he⟩).elim
termination_by T.sup id - r
decreasing_by
  have cap : s ≤ T.sup id := Finset.le_sup (f := id) hs
  omega

private theorem forest_aux {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (hUnique : ∀ r ∈ P, ∀ u ∈ P, ∀ v ∈ P, r ∣ u+1 → r ∣ v+1 → u=v)
    (W : ℕ → ℚ)
    (hCap : ∀ r ∈ P, Terminal P r → ∀ xs : List ℕ,
      List.IsChain (LeastChild P) (r::xs) →
      (∀ q ∈ r::xs, q ∈ P) → pathAbundance r xs ≤ W r)
    (T : Finset ℕ) (hTP : T ⊆ P)
    (hClose : ∀ q ∈ T, ∀ c ∈ P, LeastChild P c q → c ∈ T) :
    ∃ R : Finset ℕ, R ⊆ T ∧ (∀ r ∈ R, Terminal P r) ∧
      (∏ q ∈ T, (1+1/(q:ℚ))) ≤ ∏ r ∈ R, W r := by
  classical
  by_cases hT : T.Nonempty
  · let r := T.min' hT
    have hr : r ∈ T := T.min'_mem _
    have hterm : Terminal P r := by
      by_contra he
      obtain ⟨c,hc,hedge⟩ := least_child_exists he
      have hcT := hClose r hr c hc hedge
      have hmin := T.min'_le c hcT
      have hg := child_growth hP hc (hTP hr) hedge.1
      have hc2 := (hP c hc).1.two_le
      omega
    obtain ⟨xs,hchain,hnd,hin,hsafe⟩ := extract_path hTP hP hUnique r hr
    let path := (r::xs).toFinset
    let Q := T \ path
    have hsub : path ⊆ T := fun x hx => (hin x (List.mem_toFinset.mp hx)).1
    have hrem : Q ⊆ T := Finset.sdiff_subset
    have hQClose : ∀ q ∈ Q, ∀ c ∈ P, LeastChild P c q → c ∈ Q := by
      intro q hq c hc hd
      refine Finset.mem_sdiff.mpr ⟨hClose q (hrem hq) c hc hd, ?_⟩
      intro hpath
      exact (Finset.mem_sdiff.mp hq).2
        (List.mem_toFinset.mpr (hsafe c (List.mem_toFinset.mp hpath) q (hrem hq) hd))
    have hrpath : r ∈ path := List.mem_toFinset.mpr (List.mem_cons_self ..)
    have hnr : r ∉ Q := fun he => (Finset.mem_sdiff.mp he).2 hrpath
    have hlt : Q.card < T.card := Finset.card_lt_card
      (Finset.ssubset_iff_of_subset hrem |>.mpr ⟨r,hr,hnr⟩)
    obtain ⟨R,hRQ,hRterm,hprod⟩ := forest_aux hP hUnique W hCap Q
      (hrem.trans hTP) hQClose
    refine ⟨insert r R,Finset.insert_subset hr (hRQ.trans hrem),?_ ,?_⟩
    · intro q hq
      rcases Finset.mem_insert.mp hq with rfl | he
      · exact hterm
      · exact hRterm _ he
    · let f : ℕ → ℚ := fun q => 1+1/(q:ℚ)
      have hpw : path.prod f ≤ W r := by
        rw [show path.prod f = ((r::xs).map f).prod from List.prod_toFinset f hnd]
        simpa only [pathAbundance, f] using
          hCap r (hTP hr) hterm xs hchain (fun q hq => hTP (hin q hq).1)
      have hQ0 : 0 ≤ Q.prod f := Finset.prod_nonneg (fun i _ => by
        change 0 ≤ 1+1/(i:ℚ)
        positivity)
      have hp0 : 0 ≤ path.prod f := Finset.prod_nonneg (fun i _ => by
        change 0 ≤ 1+1/(i:ℚ)
        positivity)
      have hrR : r ∉ R := fun he => hnr (hRQ he)
      rw [Finset.prod_insert hrR, ← Finset.prod_sdiff hsub]
      change Q.prod f * path.prod f ≤ W r * R.prod W
      rw [mul_comm (W r)]
      exact mul_le_mul hprod hpw hp0 (hQ0.trans hprod)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hT]
    exact ⟨∅,by simp,by simp,by simp⟩
termination_by T.card
decreasing_by simpa only [Q,path,r,List.toFinset_cons] using hlt

/-- Bound the simple abundance by the product of caps at distinct terminals
of the selected-child paths. The path bound can depend on its terminal. -/
theorem forest_abundance_le {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (hUnique : ∀ r ∈ P, ∀ u ∈ P, ∀ v ∈ P, r ∣ u+1 → r ∣ v+1 → u=v)
    (W : ℕ → ℚ)
    (hCap : ∀ r ∈ P, Terminal P r → ∀ xs : List ℕ,
      List.IsChain (LeastChild P) (r::xs) →
      (∀ q ∈ r::xs, q ∈ P) → pathAbundance r xs ≤ W r) :
    ∃ R : Finset ℕ, R ⊆ P ∧ (∀ r ∈ R, Terminal P r) ∧
      (∏ q ∈ P, (1+1/(q:ℚ))) ≤ ∏ r ∈ R,W r :=
  forest_aux hP hUnique W hCap P Finset.Subset.rfl (fun _ _ _ hc _ => hc)

/-- Exact rational step for the recursive path coefficients. -/
theorem coefficient_step {p q m : ℕ} (hp : 2 ≤ p) (hm : 2 ≤ m)
    (he : q+1=m*p) {C : ℚ} (hC0 : 0 ≤ C) (hC2 : C ≤ 2) :
    (1+1/(p:ℚ))*(1+C/((q:ℚ)-1)) ≤ 1+(1+C/(m:ℚ))/((p:ℚ)-1) := by
  have hp' : (2:ℚ) ≤ p := by exact_mod_cast hp
  have hm' : (2:ℚ) ≤ m := by exact_mod_cast hm
  have he' : (q:ℚ)+1=(m:ℚ)*p := by exact_mod_cast he
  rw [show ((q:ℚ)-1)=(m:ℚ)*p-2 by linarith]
  have hmp : 0 < (m:ℚ)*p-2 := by nlinarith only [hp',hm',mul_nonneg (sub_nonneg.mpr hp') (sub_nonneg.mpr hm')]
  have hp1 : 0 < (p:ℚ)-1 := by linarith
  have hgap : 0 ≤ (m:ℚ)*((m:ℚ)*p-2)+C*((m:ℚ)-2*p) := by
    by_cases h : (m:ℚ) ≤ 2*p
    · have hm2 : 0 ≤ ((m:ℚ)-2)*((m:ℚ)+2) := mul_nonneg (by linarith) (by linarith)
      nlinarith only [mul_nonneg (by linarith : (0:ℚ)≤p) hm2,
        mul_nonneg (sub_nonneg.mpr hC2) (sub_nonneg.mpr h)]
    · exact add_nonneg (mul_nonneg (by linarith) hmp.le)
        (mul_nonneg hC0 (sub_nonneg.mpr (le_of_not_ge h)))
  have hmp' : 0 < (p:ℚ)*m-2 := by simpa only [mul_comm] using hmp
  field_simp [ne_of_gt hmp,ne_of_gt hmp',ne_of_gt hp1, show (m:ℚ) ≠ 0 by positivity,
    show (p:ℚ) ≠ 0 by positivity]
  nlinarith only [hgap]

theorem terminal_shift {P S : Finset ℕ} {q : ℕ}
    (hq : Odd q) (hTerminal : Terminal P q)
    (hCover : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ q+1 → r ∈ P ∨ r ∈ S) :
    ∃ k u : ℕ, 1 ≤ k ∧ Odd u ∧ q+1=2^k*u ∧ u.primeFactors ⊆ S := by
  let k := (q+1).factorization 2
  let u := ordCompl[2] (q+1)
  have h2 : 2 ∣ q+1 := by
    obtain ⟨v,hv⟩ := hq
    exact ⟨v+1,by omega⟩
  have hk : 0 < k := Nat.prime_two.factorization_pos_of_dvd (Nat.succ_ne_zero _) h2
  have ho : Odd u := Nat.coprime_two_left.mp (Nat.coprime_ordCompl Nat.prime_two (Nat.succ_ne_zero _))
  refine ⟨k,u,hk,ho,(Nat.ordProj_mul_ordCompl_eq_self (q+1) 2).symm,?_⟩
  intro r hr
  obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hr
  have hr2 : r ≠ 2 := by
    intro he
    subst r
    exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr hd)
  have hd' := hd.trans (Nat.ordCompl_dvd (q+1) 2)
  exact (hCover r hp hr2 hd').resolve_left (fun hmem => hTerminal r hmem hd')

/-- The Graham cap follows directly from the doubling lower bound on each
upward edge. -/
theorem geometry_cap {r : ℕ} {xs : List ℕ} (hr : 2 ≤ r)
    (hpath : List.IsChain (fun c q : ℕ => 2*c≤q+1) (r::xs)) :
    pathAbundance r xs ≤ 1+2/((r:ℚ)-1) := by
  induction xs generalizing r with
  | nil =>
    have hr' : (2:ℚ) ≤ r := by exact_mod_cast hr
    have hr1 : 0 < (r:ℚ)-1 := by linarith
    simp only [pathAbundance,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
    have hi : 1/(r:ℚ) ≤ 2/((r:ℚ)-1) := by
      apply (div_le_div_iff₀ (by positivity) hr1).mpr
      linarith
    linarith
  | cons q ys ih =>
    have hr' : (2:ℚ) ≤ r := by exact_mod_cast hr
    have hr1 : 0 < (r:ℚ)-1 := by linarith
    obtain ⟨hg,htail⟩ := List.isChain_cons_cons.mp hpath
    have hq2 : 2 ≤ q := by omega
    have hq' : (2:ℚ) ≤ q := by exact_mod_cast hq2
    have hg' : 2*(r:ℚ) ≤ (q:ℚ)+1 := by exact_mod_cast hg
    have hq1 : 0 < (q:ℚ)-1 := by linarith
    have hh : 2/((q:ℚ)-1) ≤ 1/((r:ℚ)-1) := by
      apply (div_le_div_iff₀ hq1 hr1).mpr
      linarith
    change (1+1/(r:ℚ))*pathAbundance q ys ≤ _
    calc
      _ ≤ (1+1/(r:ℚ))*(1+2/((q:ℚ)-1)) :=
        mul_le_mul_of_nonneg_left (ih hq2 htail) (by positivity)
      _ ≤ (1+1/(r:ℚ))*(1+1/((r:ℚ)-1)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by
        field_simp [ne_of_gt hr1, show (r:ℚ) ≠ 0 by positivity]
        <;> ring

/-- For a sufficiently large child, a multiplier below the cutoff must be
a power of two. The cover hypothesis includes both simple and core primes. -/
theorem selected_multiplier {P S : Finset ℕ} {p q : ℕ}
    (hP : ∀ z ∈ P, z.Prime ∧ z ≠ 2)
    (hFloor : ∀ z ∈ S, 2048 ≤ z)
    (hp : p ∈ P) (hq : q ∈ P) (hlarge : 2048 ≤ p)
    (hedge : LeastChild P p q)
    (hCover : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ q+1 → r ∈ P ∨ r ∈ S) :
    ∃ m : ℕ, 2 ≤ m ∧ q+1=m*p ∧
      (2048 ≤ m ∨ ∃ k ∈ Finset.Icc 1 10, m=2^k) := by
  obtain ⟨m,hm,he,hmul⟩ := even_multiplier (hP _ hp).1 (hP _ hp).2
    (hP _ hq).1 (hP _ hq).2 hedge.1
  refine ⟨m,hm,hmul,?_⟩
  by_cases hmb : 2048 ≤ m
  · exact Or.inl hmb
  right
  let u := ordCompl[2] m
  have hm0 : m ≠ 0 := by omega
  have huodd : Odd u := Nat.coprime_two_left.mp (Nat.coprime_ordCompl Nat.prime_two hm0)
  have hudvd : u ∣ m := Nat.ordCompl_dvd m 2
  have hu1 : u=1 := by
    by_contra hne
    let r := u.minFac
    have hr : r.Prime := Nat.minFac_prime hne
    have hru : r ∣ u := Nat.minFac_dvd u
    have hr2 : r ≠ 2 := fun e => (Nat.not_even_iff_odd.mpr huodd)
      (even_iff_two_dvd.mpr (e ▸ hru))
    have hrm : r ∣ m := hru.trans hudvd
    have hrd : r ∣ q+1 := by rw [hmul]; exact dvd_mul_of_dvd_left hrm p
    have hr2048 : 2048≤r := by
      rcases hCover r hr hr2 hrd with hrP | hrS
      · exact hlarge.trans (hedge.2 r hrP hrd)
      · exact hFloor r hrS
    have hrle : r ≤ m := Nat.le_of_dvd (by omega) hrm
    omega
  let k := m.factorization 2
  have heq : m=2^k := by
    have hs := (Nat.ordProj_mul_ordCompl_eq_self m 2).symm
    change m=2^k*u at hs
    simpa only [hu1,mul_one] using hs
  have hk1 : 1≤k := Nat.prime_two.factorization_pos_of_dvd hm0 (even_iff_two_dvd.mp he)
  have hk10 : k≤10 := by
    by_contra hh
    have hpow : (2:ℕ)^11≤2^k := Nat.pow_le_pow_right (by decide) (by omega)
    rw [←heq] at hpow
    exact hmb hpow
  exact ⟨k,Finset.mem_Icc.mpr ⟨hk1,hk10⟩,heq⟩

end E1052ThickPaths


namespace E1052OddGap

open scoped BigOperators

def totalVal (P : Finset ℕ) (r : ℕ) : ℕ :=
  ∑ q ∈ P, (q+1).factorization r

structure Admissible (P : Finset ℕ) : Prop where
  primes : ∀ q ∈ P, q.Prime ∧ 3 < q
  three : totalVal P 3 ≤ 4
  once : ∀ r, 3 < r → totalVal P r ≤ if r ∈ P then 1 else 0

structure Prefix (P A F : Finset ℕ) (b : ℕ) : Prop where
  subset : A ⊆ P
  sorted : ∀ q ∈ A, ∀ r ∈ P, r ∉ A → q < r
  free : ∀ r, r ∈ F ↔ r ∈ A ∧ totalVal A r = 0
  threeLeft : b + totalVal A 3 = 4

def shiftMask (q : ℕ) : Finset ℕ :=
  (q+1).primeFactors.filter fun r => 3 < r

theorem initial_prefix (P : Finset ℕ) : Prefix P ∅ ∅ 4 := by
  constructor <;> simp [totalVal]

theorem totalVal_mono {A P : Finset ℕ} (hA : A ⊆ P) (r : ℕ) :
    totalVal A r ≤ totalVal P r := by
  exact Finset.sum_le_sum_of_subset_of_nonneg hA (fun _ _ _ => Nat.zero_le _)

theorem totalVal_insert {A : Finset ℕ} {q r : ℕ} (hq : q ∉ A) :
    totalVal (insert q A) r = (q+1).factorization r + totalVal A r :=
  Finset.sum_insert hq

theorem shift_factor_lt {q r : ℕ} (hq : q.Prime) (hq3 : 3 < q)
    (hr : r.Prime) (hr3 : 3 < r) (hd : r ∣ q+1) : r < q := by
  obtain ⟨m,hm⟩ := hd
  have hqo := Nat.odd_iff.mp (hq.odd_of_ne_two (by omega))
  have hro := Nat.odd_iff.mp (hr.odd_of_ne_two (by omega))
  have he : (q+1)%2=0 := by omega
  rw [hm,Nat.mul_mod,hro,one_mul,Nat.mod_mod] at he
  have hm0 : m ≠ 0 := by
    intro hz
    rw [hz,mul_zero] at hm
    omega
  have hmul := Nat.mul_le_mul_left r (show 2 ≤ m by omega)
  omega

theorem shift_label {P : Finset ℕ} (hP : Admissible P) {q r : ℕ} (hq : q ∈ P)
    (hr : r.Prime) (hr3 : 3 < r) (hd : r ∣ q+1) :
    r ∈ P ∧ (q+1).factorization r = 1 := by
  have hpos : 0 < (q+1).factorization r :=
    hr.factorization_pos_of_dvd (Nat.succ_ne_zero q) hd
  have hterm : (q+1).factorization r ≤ totalVal P r :=
    Finset.single_le_sum (f := fun x => (x+1).factorization r) (fun _ _ => Nat.zero_le _) hq
  have hcap := hP.once r hr3
  have hm : r ∈ P := by
    by_contra hn
    simp only [if_neg hn] at hcap
    omega
  simp only [if_pos hm] at hcap
  exact ⟨hm, by omega⟩

theorem mem_shiftMask {q r : ℕ} :
    r ∈ shiftMask q ↔ r.Prime ∧ 3 < r ∧ r ∣ q+1 := by
  rw [shiftMask,Finset.mem_filter,Nat.mem_primeFactors]
  exact ⟨fun ⟨⟨hp,hd,_⟩,h3⟩ => ⟨hp,h3,hd⟩,
    fun ⟨hp,h3,hd⟩ => ⟨⟨hp,hd,Nat.succ_ne_zero q⟩,h3⟩⟩

theorem residual_three_le {P A F : Finset ℕ} {b : ℕ}
    (hP : Admissible P) (hI : Prefix P A F b) {T : Finset ℕ}
    (hTP : T ⊆ P) (hTA : Disjoint T A) : totalVal T 3 ≤ b := by
  have hs : T ∪ A ⊆ P := Finset.union_subset hTP hI.subset
  have ht := (totalVal_mono hs 3).trans hP.three
  rw [totalVal,Finset.sum_union hTA,← totalVal,← totalVal] at ht
  have hleft := hI.threeLeft
  omega

theorem residual_label_unused {P A F : Finset ℕ} {b q r : ℕ}
    (hP : Admissible P) (hI : Prefix P A F b)
    (hq : q ∈ P) (hqA : q ∉ A) (hrA : r ∈ A) (hrq : r ∈ shiftMask q) :
    r ∈ F := by
  obtain ⟨hr,hr3,hd⟩ := mem_shiftMask.mp hrq
  obtain ⟨hrP,hval⟩ := shift_label hP hq hr hr3 hd
  have ht := (totalVal_mono (Finset.insert_subset hq hI.subset) r).trans (hP.once r hr3)
  rw [totalVal_insert hqA,hval,if_pos hrP] at ht
  exact (hI.free r).mpr ⟨hrA,by omega⟩

theorem mask_subset_free {P A F : Finset ℕ} {b q : ℕ}
    (hP : Admissible P) (hI : Prefix P A F b)
    (hq : q ∈ P) (hqA : q ∉ A)
    (hA : ∀ r, r ∈ shiftMask q → r ∈ A) : shiftMask q ⊆ F :=
  fun _ hr => residual_label_unused hP hI hq hqA (hA _ hr) hr

theorem least_mask_in_prefix {P A : Finset ℕ} {q : ℕ} (hP : Admissible P)
    (hq : q ∈ P) (hLeast : ∀ r ∈ P, r ∉ A → q ≤ r) : shiftMask q ⊆ A := by
  intro r hr
  obtain ⟨hrp,hr3,hd⟩ := mem_shiftMask.mp hr
  have hrP := (shift_label hP hq hrp hr3 hd).1
  have hlt := shift_factor_lt (hP.primes q hq).1 (hP.primes q hq).2 hrp hr3 hd
  by_contra hn
  exact (Nat.not_le_of_lt hlt) (hLeast r hrP hn)

theorem shift_factorization {P : Finset ℕ} (hP : Admissible P) {q : ℕ} (hq : q ∈ P) :
    1 ≤ (q+1).factorization 2 ∧
    q+1 = 2^((q+1).factorization 2) * 3^((q+1).factorization 3) *
      (∏ r ∈ shiftMask q,r) := by
  have hp := (hP.primes q hq).1
  have hq3 := (hP.primes q hq).2
  have hodd := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have h2 : 2 ∣ q+1 := by omega
  refine ⟨Nat.prime_two.factorization_pos_of_dvd (Nat.succ_ne_zero q) h2, ?_⟩
  let M := insert 2 (insert 3 (shiftMask q))
  have hsub : (q+1).primeFactors ⊆ M := by
    intro r hr
    obtain ⟨hprime,hd,_⟩ := Nat.mem_primeFactors.mp hr
    rcases (show r=2 ∨ r=3 ∨ 3<r by have := hprime.two_le; omega) with rfl | rfl | h3
    · simp [M]
    · simp [M]
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (mem_shiftMask.mpr ⟨hprime,h3,hd⟩))
  have he := Finset.prod_subset hsub
    (f := fun r => r^((q+1).factorization r)) (by
      intro r hr hno
      have hz : (q+1).factorization r = 0 := by
        by_contra hn
        exact hno ((Nat.support_factorization q.succ).symm ▸ Finsupp.mem_support_iff.mpr hn)
      rw [hz,pow_zero])
  have h2M : 2 ∉ insert 3 (shiftMask q) := by
    simp only [Finset.mem_insert,mem_shiftMask]
    omega
  have h3M : 3 ∉ shiftMask q := by simp [mem_shiftMask]
  have hM (r : ℕ) (hr : r ∈ shiftMask q) :
      r^((q+1).factorization r) = r := by
    obtain ⟨hrp,hr3,hd⟩ := mem_shiftMask.mp hr
    rw [(shift_label hP hq hrp hr3 hd).2,pow_one]
  calc
    q+1 = ∏ r ∈ (q+1).primeFactors,r^((q+1).factorization r) :=
      Nat.prod_primeFactors_pow_factorization (Nat.succ_ne_zero q)
    _ = ∏ r ∈ M,r^((q+1).factorization r) := he
    _ = _ := by
      rw [show M = _ from rfl,Finset.prod_insert h2M,Finset.prod_insert h3M,
        Finset.prod_congr rfl hM,mul_assoc]

/-- Every genuine next member is an option, with its exact shift resources. -/
theorem legal_next {P A F : Finset ℕ} {b q : ℕ} (hP : Admissible P)
    (hI : Prefix P A F b) (hq : q ∈ P) (hqA : q ∉ A)
    (hLeast : ∀ r ∈ P, r ∉ A → q ≤ r) :
    ∃ k j : ℕ, 1≤k ∧ j≤b ∧ shiftMask q ⊆ F ∧
      q+1=2^k*3^j*(∏ r ∈ shiftMask q,r) := by
  have hb := residual_three_le hP hI (Finset.singleton_subset_iff.mpr hq)
    (by simpa using hqA : Disjoint {q} A)
  obtain ⟨hk,he⟩ := shift_factorization hP hq
  exact ⟨_,_,hk,by simpa only [totalVal,Finset.sum_singleton] using hb,
    mask_subset_free hP hI hq hqA (least_mask_in_prefix hP hq hLeast),he⟩

private theorem new_member_unused {P A F : Finset ℕ} {b q : ℕ}
    (hP : Admissible P) (hI : Prefix P A F b) (hq : q ∈ P) (hqA : q ∉ A) :
    totalVal (insert q A) q = 0 := by
  apply Finset.sum_eq_zero
  intro x hx
  rcases Finset.mem_insert.mp hx with h | hxA
  · subst x
    exact Nat.factorization_eq_zero_of_not_dvd (fun hd =>
      (Nat.lt_irrefl q) (shift_factor_lt (hP.primes q hq).1 (hP.primes q hq).2
        (hP.primes q hq).1 (hP.primes q hq).2 hd))
  · have hxP := hI.subset hxA
    have hxl := hI.sorted x hxA q hq hqA
    exact Nat.factorization_eq_zero_of_not_dvd (fun hd => (Nat.not_le_of_lt hxl)
      (shift_factor_lt (hP.primes x hxP).1 (hP.primes x hxP).2
        (hP.primes q hq).1 (hP.primes q hq).2 hd).le)

/-- The selected prime enters the prefix and is free. Its shift removes
precisely the already free labels occurring in it. -/
theorem prefix_update {P A F : Finset ℕ} {b q : ℕ}
    (hP : Admissible P) (hI : Prefix P A F b)
    (hq : q ∈ P) (hqA : q ∉ A)
    (hLeast : ∀ r ∈ P, r ∉ A → q ≤ r) :
    Prefix P (insert q A) (insert q (F \ shiftMask q)) (b-(q+1).factorization 3) where
  subset := Finset.insert_subset hq hI.subset
  sorted := by
    intro r hr p hp hnp
    have hpA : p ∉ A := fun he => hnp (Finset.mem_insert_of_mem he)
    rcases Finset.mem_insert.mp hr with he | hrA
    · subst r
      have hne : q ≠ p := fun he => hnp (he ▸ Finset.mem_insert_self q A)
      exact lt_of_le_of_ne (hLeast p hp hpA) hne
    · exact hI.sorted r hrA p hp hpA
  free := by
    intro r
    by_cases he : r = q
    · subst r
      simp [new_member_unused hP hI hq hqA]
    · have hval : r ∈ A → ((q+1).factorization r = 0 ↔ r ∉ shiftMask q) := by
        intro hr
        obtain ⟨hrp,hr3⟩ := hP.primes r (hI.subset hr)
        constructor
        · intro hz hx
          have hpos : 0 < (q+1).factorization r :=
            hrp.factorization_pos_of_dvd (Nat.succ_ne_zero q)
            (mem_shiftMask.mp hx).2.2
          omega
        · intro hn
          exact Nat.factorization_eq_zero_of_not_dvd (fun hd =>
            hn (mem_shiftMask.mpr ⟨hrp,hr3,hd⟩))
      simp only [Finset.mem_insert,he,false_or,Finset.mem_sdiff,hI.free,totalVal_insert hqA,
        Nat.add_eq_zero_iff]
      constructor
      · rintro ⟨⟨hr,ha⟩,hs⟩
        exact ⟨hr,(hval hr).mpr hs,ha⟩
      · rintro ⟨hr,hq,ha⟩
        exact ⟨⟨hr,ha⟩,(hval hr).mp hq⟩
  threeLeft := by
    have hb := residual_three_le hP hI (Finset.singleton_subset_iff.mpr hq)
      (by simpa using hqA : Disjoint {q} A)
    simp only [totalVal,Finset.sum_singleton] at hb
    rw [totalVal_insert hqA]
    have hleft := hI.threeLeft
    omega

end E1052OddGap


namespace E1052OddGap

open scoped BigOperators

/-- A residual terminal may only use odd labels in the prefix. -/
theorem terminal_mask_in_prefix {P A : Finset ℕ} {q : ℕ}
    (hP : Admissible P) (hq : q ∈ P)
    (hTerminal : ∀ r ∈ P \ A, ¬ r ∣ q+1) :
    shiftMask q ⊆ A := by
  intro r hr
  obtain ⟨hp,h3,hd⟩ := mem_shiftMask.mp hr
  have hrP := (shift_label hP hq hp h3 hd).1
  by_contra hn
  exact hTerminal r (Finset.mem_sdiff.mpr ⟨hrP,hn⟩) hd

theorem shiftMasks_disjoint {P T : Finset ℕ} (hP : Admissible P) (hT : T ⊆ P) :
    (T : Set ℕ).PairwiseDisjoint shiftMask := by
  intro p hp q hq hne
  apply Finset.disjoint_left.mpr
  intro r hpr hqr
  obtain ⟨hr,h3,hdp⟩ := mem_shiftMask.mp hpr
  have hdq := (mem_shiftMask.mp hqr).2.2
  obtain ⟨hrP,hp1⟩ := shift_label hP (hT hp) hr h3 hdp
  have hq1 := (shift_label hP (hT hq) hr h3 hdq).2
  have hpair : ({p,q} : Finset ℕ) ⊆ P :=
    Finset.insert_subset (hT hp) (Finset.singleton_subset_iff.mpr (hT hq))
  have ht := (totalVal_mono hpair r).trans (hP.once r h3)
  rw [if_pos hrP,totalVal,Finset.sum_pair hne,hp1,hq1] at ht
  omega

def endpointCost (q : ℕ) : ℕ := (shiftMask q).card + (q+1).factorization 3

theorem endpoint_cost_sum_le {P A F T : Finset ℕ} {b : ℕ}
    (hP : Admissible P) (hI : Prefix P A F b)
    (hTP : T ⊆ P) (hTA : Disjoint T A)
    (hmask : ∀ q ∈ T, shiftMask q ⊆ F) :
    (∑ q ∈ T,endpointCost q) ≤ F.card+b := by
  have hd := shiftMasks_disjoint hP hTP
  have hsub : T.biUnion shiftMask ⊆ F := by
    intro r hr
    obtain ⟨q,hq,hqr⟩ := Finset.mem_biUnion.mp hr
    exact hmask q hq hqr
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_biUnion hd] at hcard
  have hthree := residual_three_le hP hI hTP hTA
  unfold totalVal at hthree
  simpa only [endpointCost,Finset.sum_add_distrib] using add_le_add hcard hthree

theorem remaining_endpoint_count {S T : Finset ℕ} {c : ℕ}
    (hST : Disjoint S T)
    (hcost : (∑ q ∈ S ∪ T,endpointCost q) ≤ c)
    (hCharged : ∀ q ∈ T, 1 ≤ endpointCost q) :
    T.card + (∑ q ∈ S,endpointCost q) ≤ c := by
  have hcard : T.card ≤ ∑ q ∈ T,endpointCost q := by
    simpa using Finset.sum_le_sum hCharged
  rw [Finset.sum_union hST] at hcost
  omega

/-- Pay for the exact cost of each selected short endpoint and one unit
for each long charged endpoint. -/
theorem paid_endpoint_product {S : Finset ℕ} {c N : ℕ} {C : ℚ} {w : ℕ → ℚ}
    (hC : 1 ≤ C) (hw : ∀ q ∈ S, 0 ≤ w q)
    (hcost : N + (∑ q ∈ S, endpointCost q) ≤ c) :
    (∏ q ∈ S,w q) * C^N ≤
      C^c * ∏ q ∈ S,w q / C^(endpointCost q) := by
  have hC0 : 0 < C := by
    exact lt_of_lt_of_le (by decide : (0:ℚ)<1) hC
  let d := ∑ q ∈ S, endpointCost q
  have hd : d ≤ c := by
    change N+d ≤ c at hcost
    omega
  have hn : N ≤ c-d := by
    change N+d ≤ c at hcost
    omega
  have hpow : C^c = C^(c-d)*C^d := by
    rw [← pow_add,Nat.sub_add_cancel hd]
  calc
    _ ≤ (∏ q ∈ S,w q) * C^(c-d) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hC hn) (Finset.prod_nonneg hw)
    _ = _ := by
      rw [Finset.prod_div_distrib,Finset.prod_pow_eq_pow_sum]
      change (∏ q ∈ S,w q) * C^(c-d) = C^c * ((∏ q ∈ S,w q)/C^d)
      rw [hpow]
      field_simp [ne_of_gt hC0]

/-- Dropping every paid ratio below one preserves an upper bound. -/
theorem product_le_filter_gt_one {S : Finset ℕ} {g : ℕ → ℚ}
    (hG : ∀ q ∈ S, 0 ≤ g q) :
    (∏ q ∈ S,g q) ≤ ∏ q ∈ S.filter (fun q => 1<g q),g q := by
  classical
  have hsplit := Finset.prod_filter_mul_prod_filter_not S (fun q => 1<g q) g
  rw [← hsplit]
  apply mul_le_of_le_one_right
  · exact Finset.prod_nonneg fun q hq => hG q (Finset.mem_filter.mp hq).1
  · exact Finset.prod_le_one (fun q hq => hG q (Finset.mem_filter.mp hq).1)
      fun q hq => le_of_not_gt (Finset.mem_filter.mp hq).2

end E1052OddGap


namespace E1052OddGap

open scoped BigOperators
open E1052ThickPaths

def pathCap (q : ℕ) : ℚ := ((q:ℚ)+1)/((q:ℚ)-1)

theorem pathCap_ge_one {q : ℕ} (hq : 2 ≤ q) : 1 ≤ pathCap q := by
  have hp : (2:ℚ) ≤ q := by exact_mod_cast hq
  unfold pathCap
  exact (one_le_div (by linarith)).mpr (by linarith)

theorem pathCap_le_of_le {a q : ℕ} (ha : 2 ≤ a) (hle : a ≤ q) :
    pathCap q ≤ pathCap a := by
  have ha' : (2:ℚ) ≤ a := by exact_mod_cast ha
  have hle' : (a:ℚ) ≤ q := by exact_mod_cast hle
  unfold pathCap
  apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
  nlinarith only [hle']

def residualTerminal (P A : Finset ℕ) (q : ℕ) : Prop :=
  q ∈ P \ A ∧ Terminal (P \ A) q

theorem zero_cost_shift {P : Finset ℕ} (hP : Admissible P) {q : ℕ}
    (hq : q ∈ P) (h0 : endpointCost q=0) :
    ∃ k : ℕ, 1≤k ∧ q+1=2^k := by
  obtain ⟨hk,he⟩ := shift_factorization hP hq
  have hc : (shiftMask q).card = 0 := by unfold endpointCost at h0; omega
  have hv : (q+1).factorization 3=0 := by unfold endpointCost at h0; omega
  rw [Finset.card_eq_zero.mp hc,hv,pow_zero,Finset.prod_empty,mul_one,mul_one] at he
  exact ⟨_,hk,he⟩

private theorem terminal_free_mask {P A F : Finset ℕ} {b q : ℕ}
    (hP : Admissible P) (hI : Prefix P A F b) (hq : residualTerminal P A q) :
    shiftMask q ⊆ F := by
  obtain ⟨hqP,hqA⟩ := Finset.mem_sdiff.mp hq.1
  exact mask_subset_free hP hI hqP hqA
    (terminal_mask_in_prefix hP hqP hq.2)

/-- Genuine residual terminals are enumerated by the same shift options
as the first remaining member, even if they occur later in the completion. -/
theorem legal_terminal {P A F : Finset ℕ} {b q : ℕ}
    (hP : Admissible P) (hI : Prefix P A F b) (hq : residualTerminal P A q) :
    ∃ k j : ℕ, 1≤k ∧ j≤b ∧ shiftMask q ⊆ F ∧
      q+1=2^k*3^j*(∏ r ∈ shiftMask q,r) := by
  obtain ⟨hqP,hqA⟩ := Finset.mem_sdiff.mp hq.1
  have hb := residual_three_le hP hI (Finset.singleton_subset_iff.mpr hqP)
    (by simpa using hqA : Disjoint {q} A)
  obtain ⟨hk,he⟩ := shift_factorization hP hqP
  exact ⟨_,_,hk,by simpa only [totalVal,Finset.sum_singleton] using hb,
    terminal_free_mask hP hI hq,he⟩

private theorem donor_unique {P : Finset ℕ} (hP : Admissible P)
    {r p q : ℕ} (hr : r ∈ P) (hp : p ∈ P) (hq : q ∈ P)
    (hdp : r ∣ p+1) (hdq : r ∣ q+1) : p = q := by
  by_contra hne
  have hdisj := shiftMasks_disjoint hP (show P ⊆ P from Finset.Subset.rfl)
  obtain ⟨hrp,hr3⟩ := hP.primes r hr
  exact Finset.disjoint_left.mp (hdisj hp hq hne)
    (mem_shiftMask.mpr ⟨hrp,hr3,hdp⟩) (mem_shiftMask.mpr ⟨hrp,hr3,hdq⟩)

private theorem prod_split {T : Finset ℕ} {f : ℕ → ℚ}
    (K : ℕ → Prop) [DecidablePred K] :
    (∏ q ∈ T,f q) = (∏ q ∈ T.filter K,f q) * (∏ q ∈ T.filter (fun q => ¬K q),f q) :=
  (Finset.prod_filter_mul_prod_filter_not T K f).symm

private theorem terminal_pack_bound {P A F R : Finset ℕ} {b B : ℕ}
    {w : ℕ → ℚ} {Wf Wp Wt : ℚ}
    (hP : Admissible P) (hI : Prefix P A F b) (hB : 2≤B)
    (hR : ∀ r ∈ R, residualTerminal P A r)
    (hw : ∀ q, 0≤w q)
    (hFree : ∀ T : Finset ℕ,
      (∀ r ∈ T, residualTerminal P A r ∧ r≤B ∧ endpointCost r=0) →
      (∏ r ∈ T,w r) ≤ Wf)
    (hPaid : ∀ T : Finset ℕ,
      (∀ r ∈ T, residualTerminal P A r ∧ r≤B ∧ 0<endpointCost r ∧
        1<w r/(pathCap B)^(endpointCost r)) →
      (T : Set ℕ).PairwiseDisjoint shiftMask →
      (∀ r ∈ T, shiftMask r ⊆ F) → totalVal T 3 ≤ b →
      (∏ r ∈ T,w r/(pathCap B)^(endpointCost r)) ≤ Wp)
    (hLong : ∀ T : Finset ℕ,
      (∀ r ∈ T, residualTerminal P A r ∧ B<r ∧ endpointCost r=0) →
      (∏ r ∈ T,pathCap r) ≤ Wt) :
    (∏ r ∈ R,(if r≤B then w r else pathCap r)) ≤
      (pathCap B)^(F.card+b)*Wf*Wp*Wt := by
  classical
  let near := R.filter (fun r => r≤B)
  let far := R.filter (fun r => ¬r≤B)
  let nf := near.filter (fun r => endpointCost r=0)
  let np := near.filter (fun r => ¬endpointCost r=0)
  let ff := far.filter (fun r => endpointCost r=0)
  let fp := far.filter (fun r => ¬endpointCost r=0)
  let ratio := fun r => w r/(pathCap B)^(endpointCost r)
  let paid := np.filter (fun r => 1<ratio r)
  have hn (r : ℕ) (hr : r ∈ near) : residualTerminal P A r ∧ r≤B :=
    ⟨hR r (Finset.mem_filter.mp hr).1,(Finset.mem_filter.mp hr).2⟩
  have hl (r : ℕ) (hr : r ∈ far) : residualTerminal P A r ∧ B<r :=
    ⟨hR r (Finset.mem_filter.mp hr).1, Nat.lt_of_not_ge (Finset.mem_filter.mp hr).2⟩
  have hnf (r : ℕ) (hr : r ∈ nf) : residualTerminal P A r ∧ r≤B ∧ endpointCost r=0 := by
    obtain ⟨hnear,hcost⟩ := Finset.mem_filter.mp hr
    exact ⟨(hn r hnear).1,(hn r hnear).2,hcost⟩
  have hnp (r : ℕ) (hr : r ∈ np) : residualTerminal P A r ∧ r≤B ∧ 0<endpointCost r := by
    obtain ⟨hnear,hcost⟩ := Finset.mem_filter.mp hr
    exact ⟨(hn r hnear).1,(hn r hnear).2,Nat.pos_of_ne_zero hcost⟩
  have hff (r : ℕ) (hr : r ∈ ff) : residualTerminal P A r ∧ B<r ∧ endpointCost r=0 := by
    obtain ⟨hfar,hcost⟩ := Finset.mem_filter.mp hr
    exact ⟨(hl r hfar).1,(hl r hfar).2,hcost⟩
  have hfp (r : ℕ) (hr : r ∈ fp) : residualTerminal P A r ∧ B<r ∧ 0<endpointCost r := by
    obtain ⟨hfar,hcost⟩ := Finset.mem_filter.mp hr
    exact ⟨(hl r hfar).1,(hl r hfar).2,Nat.pos_of_ne_zero hcost⟩
  have hrT (T : Finset ℕ) (ht : ∀ r ∈ T, residualTerminal P A r) :
      T ⊆ P ∧ Disjoint T A ∧ ∀ r ∈ T, shiftMask r ⊆ F := by
    exact ⟨fun r hr => (Finset.mem_sdiff.mp (ht r hr).1).1,
      Finset.disjoint_left.mpr (fun r hr => (Finset.mem_sdiff.mp (ht r hr).1).2),
      fun r hr => terminal_free_mask hP hI (ht r hr)⟩
  have hp (r : ℕ) (hr : r ∈ paid) :
      residualTerminal P A r ∧ r≤B ∧ 0<endpointCost r ∧ 1<ratio r := by
    obtain ⟨hn',hgt⟩ := Finset.mem_filter.mp hr
    exact ⟨(hnp r hn').1,(hnp r hn').2.1,(hnp r hn').2.2,hgt⟩
  have hpaidData := hrT paid (fun r hr => (hp r hr).1)
  have hpaid := hPaid paid hp (shiftMasks_disjoint hP hpaidData.1) hpaidData.2.2
    (residual_three_le hP hI hpaidData.1 hpaidData.2.1)
  have hc : 1 ≤ pathCap B := pathCap_ge_one hB
  have hc0 : 0 ≤ pathCap B := (by decide : (0:ℚ)≤1).trans hc
  have hratio (r : ℕ) : 0 ≤ ratio r := div_nonneg (hw r) (pow_nonneg hc0 _)
  have hpaidAll := (product_le_filter_gt_one (S:=np) (fun r _ => hratio r)).trans hpaid
  have hsplitPaid : Disjoint np fp := Finset.disjoint_left.mpr (fun r hn' hf' =>
    (Nat.not_le_of_lt (hfp r hf').2.1) (hnp r hn').2.1)
  have hd := hrT (np ∪ fp) (fun r hr => by
    rcases Finset.mem_union.mp hr with hn'|hf'
    · exact (hnp r hn').1
    · exact (hfp r hf').1)
  have hcount := remaining_endpoint_count hsplitPaid
    (endpoint_cost_sum_le hP hI hd.1 hd.2.1 hd.2.2)
    (fun r hr => (hfp r hr).2.2)
  have hfarNonneg (r : ℕ) (hfar : B<r) : 0≤pathCap r :=
    (by decide : (0:ℚ)≤1).trans (pathCap_ge_one (by omega))
  have hfpBound : (∏ r ∈ fp,pathCap r) ≤ (pathCap B)^fp.card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod
      (fun r hr => hfarNonneg r (hfp r hr).2.1)
      fun r hr => pathCap_le_of_le hB (Nat.le_of_lt (hfp r hr).2.1)
  have hnfBound := hFree nf hnf
  have hffBound := hLong ff hff
  have hnf0 : 0 ≤ ∏ r ∈ nf,w r := Finset.prod_nonneg fun r _ => hw r
  have hff0 : 0 ≤ ∏ r ∈ ff,pathCap r := Finset.prod_nonneg fun r hr =>
    hfarNonneg r (hff r hr).2.1
  have hfp0 : 0 ≤ ∏ r ∈ fp,pathCap r := Finset.prod_nonneg fun r hr =>
    hfarNonneg r (hfp r hr).2.1
  have hnp0 : 0 ≤ ∏ r ∈ np,w r := Finset.prod_nonneg fun r _ => hw r
  have hpaidBound : (∏ r ∈ np,w r)*(∏ r ∈ fp,pathCap r) ≤ (pathCap B)^(F.card+b)*Wp := by
    calc
      _ ≤ (∏ r ∈ np,w r)*(pathCap B)^fp.card :=
        mul_le_mul_of_nonneg_left hfpBound hnp0
      _ ≤ (pathCap B)^(F.card+b) * ∏ r ∈ np,ratio r :=
        paid_endpoint_product hc (fun r _ => hw r) hcount
      _ ≤ _ := mul_le_mul_of_nonneg_left hpaidAll (pow_nonneg hc0 _)
  have h0split :
      (∏ r ∈ R,(if r≤B then w r else pathCap r)) =
        (∏ r ∈ near,w r)*(∏ r ∈ far,pathCap r) := by
    rw [prod_split (fun r => r≤B)]
    congr 1
    · exact Finset.prod_congr rfl fun r hr => if_pos (Finset.mem_filter.mp hr).2
    · exact Finset.prod_congr rfl fun r hr => if_neg (Finset.mem_filter.mp hr).2
  have hnSplit : (∏ r ∈ near,w r) = (∏ r ∈ nf,w r)*(∏ r ∈ np,w r) :=
    prod_split (fun r => endpointCost r=0)
  have hfSplit : (∏ r ∈ far,pathCap r) = (∏ r ∈ ff,pathCap r)*(∏ r ∈ fp,pathCap r) :=
    prod_split (fun r => endpointCost r=0)
  rw [h0split,hnSplit,hfSplit]
  calc
    _ = ((∏ r ∈ nf,w r)*(∏ r ∈ ff,pathCap r))*((∏ r ∈ np,w r)*(∏ r ∈ fp,pathCap r)) := by ring
    _ ≤ (Wf*Wt)*((pathCap B)^(F.card+b)*Wp) :=
      mul_le_mul (mul_le_mul hnfBound hffBound hff0 (hnf0.trans hnfBound))
        hpaidBound (mul_nonneg hnp0 hfp0)
        (mul_nonneg (hnf0.trans hnfBound) (hff0.trans hffBound))
    _ = _ := by ring

/-- Any certified upper bound on disjoint paid endpoint selections gives a
sound residual abundance bound. The far free endpoints are handled by their
Mersenne tail estimate. -/
theorem packing_abundance_le {P A F : Finset ℕ} {b B : ℕ}
    {w : ℕ → ℚ} {Wf Wp Wt : ℚ}
    (hP : Admissible P) (hI : Prefix P A F b) (hB : 2≤B)
    (hw : ∀ q, 0≤w q)
    (hNear : ∀ r, residualTerminal P A r → r≤B → ∀ xs : List ℕ,
      List.IsChain (LeastChild (P \ A)) (r::xs) →
      (∀ q ∈ r::xs, q ∈ P \ A) → pathAbundance r xs≤w r)
    (hFree : ∀ T : Finset ℕ,
      (∀ r ∈ T, residualTerminal P A r ∧ r≤B ∧ endpointCost r=0) →
      (∏ r ∈ T,w r) ≤ Wf)
    (hPaid : ∀ T : Finset ℕ,
      (∀ r ∈ T, residualTerminal P A r ∧ r≤B ∧ 0<endpointCost r ∧
        1<w r/(pathCap B)^(endpointCost r)) →
      (T : Set ℕ).PairwiseDisjoint shiftMask →
      (∀ r ∈ T, shiftMask r ⊆ F) → totalVal T 3 ≤ b →
      (∏ r ∈ T,w r/(pathCap B)^(endpointCost r)) ≤ Wp)
    (hLong : ∀ T : Finset ℕ,
      (∀ r ∈ T, residualTerminal P A r ∧ B<r ∧ endpointCost r=0) →
      (∏ r ∈ T,pathCap r) ≤ Wt) :
    (∏ q ∈ P \ A,(1+1/(q:ℚ))) ≤ (pathCap B)^(F.card+b)*Wf*Wp*Wt := by
  let Q := P \ A
  have hQP : Q ⊆ P := Finset.sdiff_subset
  have hQr (r : ℕ) (hr : r∈Q) : r.Prime ∧ r≠2 := by
    obtain ⟨hp,h3⟩ := hP.primes r (hQP hr)
    exact ⟨hp,by omega⟩
  have hU (r : ℕ) (hr : r∈Q) (p : ℕ) (hp : p∈Q) (q : ℕ) (hq : q∈Q)
      (hdp : r ∣ p+1) (hdq : r ∣ q+1) : p=q :=
    donor_unique hP (hQP hr) (hQP hp) (hQP hq) hdp hdq
  let W : ℕ → ℚ := fun r => if r≤B then w r else pathCap r
  have hCap (r : ℕ) (hr : r∈Q) (hTerm : Terminal Q r) (xs : List ℕ)
      (hChain : List.IsChain (LeastChild Q) (r::xs))
      (hMem : ∀ q∈r::xs,q∈Q) : pathAbundance r xs≤W r := by
    by_cases hle : r≤B
    · simpa only [W,if_pos hle] using hNear r ⟨hr,hTerm⟩ hle xs hChain hMem
    · have hr2 := (hQr r hr).1.two_le
      have hGeo := hChain.imp_of_mem_imp (S := fun p q => 2*p≤q+1)
        fun p q hp hq he => child_growth hQr (hMem p hp) (hMem q hq) he.1
      have hr' : (2:ℚ) ≤ r := by exact_mod_cast hr2
      have hd : (r:ℚ)-1 ≠ 0 := by linarith
      calc
        _ ≤ 1+2/((r:ℚ)-1) := geometry_cap hr2 hGeo
        _ = _ := by
          dsimp only [W]
          rw [if_neg hle,pathCap]
          field_simp [hd] <;> ring
  obtain ⟨T,hT,hTerm,hAb⟩ := forest_abundance_le hQr hU W hCap
  exact hAb.trans (terminal_pack_bound hP hI hB
    (fun r hr => ⟨hT hr,hTerm r hr⟩) hw hFree hPaid hLong)

end E1052OddGap


namespace E1052OddGap

open scoped BigOperators
open E1052ThickPaths

def abundance (A : Finset ℕ) : ℚ := ∏ q ∈ A,(1+1/(q:ℚ))

theorem abundance_prefix_mul {P A : Finset ℕ} (hA : A⊆P) :
    abundance P = abundance A * abundance (P \ A) := by
  unfold abundance
  rw [mul_comm,Finset.prod_sdiff hA]

/-- A completion below T places each residual prime above the exact
next-prime lower bound used in the search. -/
theorem remaining_prime_lower {P A : Finset ℕ} {T : ℚ} {q : ℕ}
    (hP : Admissible P) (hA : A⊆P) (hq : q∈P \ A) (hT : abundance P<T) :
    abundance A<T ∧ abundance A/(T-abundance A)<(q:ℚ) := by
  have hA0 : 0<abundance A := Finset.prod_pos (fun r _ => by positivity)
  have hq0 : (0:ℚ)<q := by
    exact_mod_cast (hP.primes q (Finset.mem_sdiff.mp hq).1).1.pos
  have hQ1 : 1≤abundance (P \ A) :=
    Finset.one_le_prod (fun r _ => by linarith [show 0≤1/(r:ℚ) by positivity])
  have hRle : abundance A≤abundance P := by
    rw [abundance_prefix_mul hA]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hQ1 hA0.le
  have hRlt := hRle.trans_lt hT
  have hsingle : 1+1/(q:ℚ)≤abundance (P \ A) := by
    unfold abundance
    rw [← Finset.prod_singleton (fun r : ℕ => 1+1/(r:ℚ)) q]
    exact Finset.prod_le_prod_of_subset_of_one_le
      (Finset.singleton_subset_iff.mpr hq)
      (fun _ _ => by positivity)
      (fun r _ _ => by linarith [show 0≤1/(r:ℚ) by positivity])
  have hprodLess : abundance A*abundance (P \ A)<T := by
    rwa [← abundance_prefix_mul hA]
  have hsmall := (mul_le_mul_of_nonneg_left hsingle hA0.le).trans_lt hprodLess
  rw [mul_add,mul_one,mul_one_div] at hsmall
  refine ⟨hRlt,(div_lt_iff₀ (sub_pos.mpr hRlt)).mpr ?_⟩
  have he : abundance A/(q:ℚ)<T-abundance A := by linarith
  simpa only [mul_comm] using (div_lt_iff₀ hq0).mp he

/-- Coarse tail estimate, inclusive at the lower cutoff. The external
free-endpoint bound can be obtained by a Mersenne tail strictly above B−1. -/
theorem coarse_abundance_le {P A F : Finset ℕ} {b B : ℕ} {Wt : ℚ}
    (hP : Admissible P) (hI : Prefix P A F b) (hB : 2≤B)
    (hLo : ∀ r∈P \ A, B≤r)
    (hTail : ∀ T : Finset ℕ, (∀ r∈T, residualTerminal P A r ∧ endpointCost r=0) →
      (∏ r∈T,pathCap r)≤Wt) :
    abundance (P \ A) ≤ (pathCap B)^(F.card+b)*Wt := by
  classical
  let Q := P \ A
  have hQP : Q⊆P := Finset.sdiff_subset
  have hQ (q : ℕ) (hq : q∈Q) : q.Prime ∧ q≠2 := by
    obtain ⟨hp,h3⟩ := hP.primes q (hQP hq)
    exact ⟨hp,by omega⟩
  have hUniq (r : ℕ) (hr : r∈Q) (p : ℕ) (hp : p∈Q) (q : ℕ) (hq : q∈Q)
      (hdp : r∣p+1) (hdq : r∣q+1) : p=q := by
    by_contra hne
    obtain ⟨hrp,hr3⟩ := hP.primes r (hQP hr)
    exact Finset.disjoint_left.mp (shiftMasks_disjoint hP hQP hp hq hne)
      (mem_shiftMask.mpr ⟨hrp,hr3,hdp⟩) (mem_shiftMask.mpr ⟨hrp,hr3,hdq⟩)
  have hCap (r : ℕ) (hr : r∈Q) (_ : Terminal Q r) (xs : List ℕ)
      (hChain : List.IsChain (LeastChild Q) (r::xs))
      (hMembers : ∀ q∈r::xs,q∈Q) : pathAbundance r xs≤pathCap r := by
    have hn := (hQ r hr).1.two_le
    have hg := hChain.imp_of_mem_imp (S:=fun p q => 2*p≤q+1) fun p q hp hq e =>
      child_growth hQ (hMembers p hp) (hMembers q hq) e.1
    have hn' : (2:ℚ)≤r := by exact_mod_cast hn
    have hd : (r:ℚ)-1≠0 := by linarith
    calc
      _ ≤ 1+2/((r:ℚ)-1) := geometry_cap hn hg
      _ = _ := by unfold pathCap; field_simp [hd] <;> ring
  obtain ⟨R,hRQ,hTerm,hProd⟩ := forest_abundance_le hQ hUniq pathCap hCap
  let Bf := R.filter (fun r => endpointCost r=0)
  let Bp := R.filter (fun r => ¬endpointCost r=0)
  have hBf (r : ℕ) (hr : r∈Bf) : residualTerminal P A r ∧ endpointCost r=0 := by
    obtain ⟨hrR,hz⟩ := Finset.mem_filter.mp hr
    exact ⟨⟨hRQ hrR,hTerm r hrR⟩,hz⟩
  have hBp (r : ℕ) (hr : r∈Bp) : residualTerminal P A r ∧ 1≤endpointCost r := by
    obtain ⟨hrR,hn⟩ := Finset.mem_filter.mp hr
    exact ⟨⟨hRQ hrR,hTerm r hrR⟩,Nat.pos_of_ne_zero hn⟩
  have hBpP : Bp⊆P := fun r hr => hQP (hBp r hr).1.1
  have hBpA : Disjoint Bp A := Finset.disjoint_left.mpr
    (fun r hr => (Finset.mem_sdiff.mp (hBp r hr).1.1).2)
  have hMask (r : ℕ) (hr : r∈Bp) : shiftMask r⊆F := by
    obtain ⟨hqP,hqA⟩ := Finset.mem_sdiff.mp (hBp r hr).1.1
    exact mask_subset_free hP hI hqP hqA
      (terminal_mask_in_prefix hP hqP (hBp r hr).1.2)
  have hCount : Bp.card≤F.card+b := by
    have hC := endpoint_cost_sum_le hP hI hBpP hBpA hMask
    have h1 : Bp.card≤∑ q∈Bp,endpointCost q := by
      simpa using Finset.sum_le_sum (fun q hq => (hBp q hq).2)
    exact h1.trans hC
  have hc : 1≤pathCap B := pathCap_ge_one hB
  have hcapBp :
      (∏ r∈Bp,pathCap r)≤(pathCap B)^(F.card+b) := by
    apply le_trans _ (pow_le_pow_right₀ hc hCount)
    rw [←Finset.prod_const]
    exact Finset.prod_le_prod
      (fun r hr => le_trans zero_le_one (pathCap_ge_one (hB.trans (hLo r (hBp r hr).1.1))))
      (fun r hr => pathCap_le_of_le hB (hLo r (hBp r hr).1.1))
  have hcapBf := hTail Bf hBf
  have hBf0 : 0≤∏ r∈Bf,pathCap r := Finset.prod_nonneg (fun r hr =>
    le_trans zero_le_one (pathCap_ge_one (hB.trans (hLo r (hBf r hr).1.1))))
  calc
    _ ≤ ∏ r∈R,pathCap r := hProd
    _ = (∏ r∈Bp,pathCap r)*(∏ r∈Bf,pathCap r) := by
      rw [mul_comm]
      exact (Finset.prod_filter_mul_prod_filter_not R (fun r => endpointCost r=0) pathCap).symm
    _ ≤ _ := mul_le_mul hcapBp hcapBf hBf0 (pow_nonneg (zero_le_one.trans hc) _)

end E1052OddGap


namespace E1052OddGap

open scoped BigOperators

private theorem prefix_mask_subset {P A F : Finset ℕ} {b q : ℕ}
    (hP : Admissible P) (hI : Prefix P A F b) (hq : q∈A) :
    shiftMask q⊆A := by
  intro r hr
  obtain ⟨hrp,hr3,hd⟩ := mem_shiftMask.mp hr
  have hqP := hI.subset hq
  have hrP := (shift_label hP hqP hrp hr3 hd).1
  have hl := shift_factor_lt (hP.primes q hqP).1 (hP.primes q hqP).2 hrp hr3 hd
  by_contra hnot
  exact (Nat.not_le_of_lt hl) (hI.sorted q hq r hrP hnot).le

theorem prefix_spent_labels {P A F : Finset ℕ} {b : ℕ}
    (hP : Admissible P) (hI : Prefix P A F b) :
    A.biUnion shiftMask = A \ F := by
  ext r
  constructor
  · intro hr
    obtain ⟨q,hq,hrq⟩ := Finset.mem_biUnion.mp hr
    refine Finset.mem_sdiff.mpr ⟨prefix_mask_subset hP hI hq hrq,?_⟩
    intro hF
    have hZero := ((hI.free r).mp hF).2
    obtain ⟨hrp,hr3,hd⟩ := mem_shiftMask.mp hrq
    have hval := (shift_label hP (hI.subset hq) hrp hr3 hd).2
    have hle : (q+1).factorization r ≤ totalVal A r :=
      Finset.single_le_sum (f:=fun v => (v+1).factorization r)
        (fun _ _ => Nat.zero_le _) hq
    rw [hval,hZero] at hle
    omega
  · intro hr
    obtain ⟨hrA,hrF⟩ := Finset.mem_sdiff.mp hr
    by_contra hno
    have hz : totalVal A r=0 := by
      apply Finset.sum_eq_zero
      intro q hq
      exact Nat.factorization_eq_zero_of_not_dvd (fun hd => hno
        (Finset.mem_biUnion.mpr ⟨q,hq,mem_shiftMask.mpr
          ⟨(hP.primes r (hI.subset hrA)).1,(hP.primes r (hI.subset hrA)).2,hd⟩⟩))
    exact hrF ((hI.free r).mpr ⟨hrA,hz⟩)

/-- The prefix products cancel every consumed odd prime exactly once. -/
theorem prefix_balance {P A F : Finset ℕ} {b : ℕ}
    (hP : Admissible P) (hI : Prefix P A F b) :
    (∏ q∈A,(q+1))*(∏ q∈F,q) =
      2^(totalVal A 2)*3^(totalVal A 3)*(∏ q∈A,q) := by
  have hF : F⊆A := fun r hr => ((hI.free r).mp hr).1
  have shifts : (∏ q∈A,(q+1)) =
      (∏ q∈A,(2^((q+1).factorization 2)*3^((q+1).factorization 3)*(∏ r∈shiftMask q,r))) :=
    Finset.prod_congr rfl fun q hq => (shift_factorization hP (hI.subset hq)).2
  rw [shifts]
  simp only [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
  rw [← Finset.prod_biUnion (shiftMasks_disjoint hP hI.subset),
    prefix_spent_labels hP hI,mul_assoc,Finset.prod_sdiff hF]
  rfl

theorem abundance_as_quotient {P A : Finset ℕ} (hP : Admissible P) (hA : A⊆P) :
    abundance A = (∏ q∈A,((q:ℚ)+1))/(∏ q∈A,(q:ℚ)) := by
  rw [abundance,←Finset.prod_div_distrib]
  refine Finset.prod_congr rfl (fun q hq => ?_)
  have hq0 : 0<(q:ℚ) := by exact_mod_cast (hP.primes q (hA hq)).1.pos
  field_simp [ne_of_gt hq0]

theorem prefix_abundance {P A F : Finset ℕ} {b : ℕ}
    (hP : Admissible P) (hI : Prefix P A F b) :
    abundance A =
      ((2:ℚ)^(totalVal A 2)*3^(totalVal A 3))/(∏ q∈F,(q:ℚ)) := by
  have hF : F⊆A := fun r hr => ((hI.free r).mp hr).1
  have hA0 : 0 < ∏ q∈A,(q:ℚ) := Finset.prod_pos
    fun q hq => by exact_mod_cast (hP.primes q (hI.subset hq)).1.pos
  have hF0 : 0 < ∏ q∈F,(q:ℚ) := Finset.prod_pos
    fun q hq => by exact_mod_cast (hP.primes q (hI.subset (hF hq))).1.pos
  rw [abundance_as_quotient hP hI.subset]
  apply (div_eq_div_iff (ne_of_gt hA0) (ne_of_gt hF0)).mpr
  have he := congrArg (fun z : ℕ => (z:ℚ)) (prefix_balance hP hI)
  push_cast at he
  exact he

def gapTarget : ℚ := 243/128

def gapLower : ℚ := gapTarget*((2:ℚ)^128/(2^128+1))

def scoreNum (E : ℕ) : ℕ := 2^(E+7)

def scoreDen (b : ℕ) (F : Finset ℕ) : ℕ := 3^(b+1)*(∏ q∈F,q)

theorem scoreDen_pos {P A F : Finset ℕ} {b : ℕ}
    (hP : Admissible P) (hI : Prefix P A F b) : 0<scoreDen b F := by
  unfold scoreDen
  exact Nat.mul_pos (Nat.pow_pos (by decide)) (Finset.prod_pos
    (fun q hq => (hP.primes q (hI.subset ((hI.free q).mp hq).1)).1.pos))

theorem prefix_score {P A F : Finset ℕ} {b E : ℕ}
    (hP : Admissible P) (hI : Prefix P A F b) (hE : totalVal A 2=E) :
    abundance A/gapTarget = (scoreNum E:ℚ)/scoreDen b F := by
  have hF0 : 0 < ∏ q∈F,(q:ℚ) := Finset.prod_pos
    fun q hq => by exact_mod_cast (hP.primes q (hI.subset ((hI.free q).mp hq).1)).1.pos
  have h3 : (3:ℚ)^(totalVal A 3) * 3^(b+1)=243 := by
    have htime := hI.threeLeft
    rw [←pow_add,show totalVal A 3+(b+1)=5 by omega]
    decide
  have h2 : (2:ℚ)^(E+7)=(2:ℚ)^E*128 := by
    rw [pow_add]
    norm_num
  rw [prefix_abundance hP hI,hE]
  unfold scoreNum scoreDen gapTarget
  push_cast
  rw [h2]
  field_simp [ne_of_gt hF0]
  exact h3

theorem integer_gap_test {N D M : ℕ} (hND : N<D) :
    N<M*(D-N) ↔ (N:ℚ)/D<(M:ℚ)/(M+1) := by
  have hD : 0<(D:ℚ) := by exact_mod_cast (show 0<D by omega)
  rw [div_lt_div_iff₀ hD (by positivity)]
  have he : ((D-N:ℕ):ℚ)=(D:ℚ)-N := Nat.cast_sub hND.le
  constructor
  · intro h
    have hh : (N:ℚ)<(M:ℚ)*((D-N:ℕ):ℚ) := by exact_mod_cast h
    rw [he] at hh
    nlinarith only [hh]
  · intro h
    have hh : (N:ℚ)<(M:ℚ)*((D-N:ℕ):ℚ) := by rw [he]; nlinarith only [h]
    exact_mod_cast hh

theorem prefix_below_target {P A F : Finset ℕ} {b E : ℕ}
    (hP : Admissible P) (hI : Prefix P A F b) (hE : totalVal A 2=E) :
    abundance A<gapTarget ↔ scoreNum E<scoreDen b F := by
  have hG0 : 0<gapTarget := by norm_num [gapTarget]
  have hD0 : 0<(scoreDen b F:ℚ) := by exact_mod_cast scoreDen_pos hP hI
  calc
    _ ↔ abundance A/gapTarget<1 := by rw [div_lt_one hG0]
    _ ↔ _ := by
      rw [prefix_score hP hI hE,div_lt_one hD0]
      exact_mod_cast Iff.rfl

theorem prefix_below_gap {P A F : Finset ℕ} {b E : ℕ}
    (hP : Admissible P) (hI : Prefix P A F b) (hE : totalVal A 2=E)
    (hBelow : abundance A<gapTarget) :
    abundance A<gapLower ↔ scoreNum E<2^128*(scoreDen b F-scoreNum E) := by
  have hG0 : 0<gapTarget := by norm_num [gapTarget]
  rw [integer_gap_test (M:=2^128) ((prefix_below_target hP hI hE).mp hBelow),
    ←prefix_score hP hI hE]
  push_cast
  rw [div_lt_iff₀ hG0]
  norm_num [gapLower,mul_comm]

/-- The integer threshold uses the reduced prefix ratio, with no rational
floor computation in the numerical search. -/
theorem integer_remaining_prime_lower {P A F : Finset ℕ} {b E q : ℕ}
    (hP : Admissible P) (hI : Prefix P A F b) (hE : totalVal A 2=E)
    (hq : q∈P \ A) (hBelow : abundance P<gapTarget) :
    scoreNum E/(scoreDen b F-scoreNum E)+1 ≤ q := by
  let N := scoreNum E
  let D := scoreDen b F
  obtain ⟨hA,hBound⟩ := remaining_prime_lower hP hI.subset hq hBelow
  have hND : N<D := (prefix_below_target hP hI hE).mp hA
  have ht : 0<gapTarget := by norm_num [gapTarget]
  have hd : 0<(D:ℚ) := by exact_mod_cast scoreDen_pos hP hI
  have hn : (N:ℚ)<D := by exact_mod_cast hND
  have he : abundance A/(gapTarget-abundance A)=(N:ℚ)/((D:ℚ)-N) := by
    apply (div_eq_div_iff (sub_pos.mpr hA).ne' (sub_pos.mpr hn).ne').mpr
    have hs := (div_eq_div_iff ht.ne' hd.ne').mp (prefix_score hP hI hE)
    change abundance A*(D:ℚ)=(N:ℚ)*gapTarget at hs
    nlinarith only [hs]
  rw [he] at hBound
  have hCross := (div_lt_iff₀ (sub_pos.mpr hn)).mp hBound
  rw [←Nat.cast_sub hND.le] at hCross
  have hnlt : N<q*(D-N) := by exact_mod_cast hCross
  exact Nat.succ_le_of_lt ((Nat.div_lt_iff_lt_mul (Nat.sub_pos_of_lt hND)).mpr hnlt)

end E1052OddGap


namespace E1052OddGap

open scoped BigOperators

/-- The semantic meaning of a numerical search state. The sorted prefix
itself is a proof index and need not be stored by the executable verifier. -/
structure StateMatch (P A F : Finset ℕ) (b E lo : ℕ) : Prop where
  isPrefix : Prefix P A F b
  twos : totalVal A 2=E
  lower : ∀ q∈P \ A, lo≤q

theorem initial_match {P : Finset ℕ} (hP : Admissible P) :
    StateMatch P ∅ ∅ 4 0 5 where
  isPrefix := initial_prefix P
  twos := by simp [totalVal]
  lower := by
    intro q hq
    obtain ⟨hp,hq3⟩ := hP.primes q (Finset.mem_sdiff.mp hq).1
    by_contra hn
    have he : q=4 := by omega
    rw [he] at hp
    exact (by decide : ¬Nat.Prime 4) hp

theorem step_match {P A F : Finset ℕ} {b E lo q : ℕ}
    (hP : Admissible P) (hM : StateMatch P A F b E lo)
    (hq : q∈P \ A) (hLeast : ∀ r∈P \ A, q≤r) :
    StateMatch P (insert q A) (insert q (F \ shiftMask q))
      (b-(q+1).factorization 3) (E+(q+1).factorization 2) (q+1) := by
  obtain ⟨hqP,hqA⟩ := Finset.mem_sdiff.mp hq
  refine ⟨prefix_update hP hM.isPrefix hqP hqA
    (fun r hr hra => hLeast r (Finset.mem_sdiff.mpr ⟨hr,hra⟩)),?_,?_⟩
  · rw [totalVal_insert hqA,hM.twos,add_comm]
  · intro r hr
    obtain ⟨hrP,hrA⟩ := Finset.mem_sdiff.mp hr
    have hne : r≠q := fun he => hrA (Finset.mem_insert.mpr (Or.inl he))
    have hnot : r∉A := fun h => hrA (Finset.mem_insert_of_mem h)
    exact Nat.succ_le_of_lt (lt_of_le_of_ne
      (hLeast r (Finset.mem_sdiff.mpr ⟨hrP,hnot⟩)) hne.symm)

theorem abundance_mono {P A : Finset ℕ} (hA : A⊆P) : abundance A≤abundance P := by
  unfold abundance
  exact Finset.prod_le_prod_of_subset_of_one_le hA
    (fun _ _ => by positivity)
    (fun q _ _ => by linarith [show 0≤1/(q:ℚ) by positivity])

theorem score_prefix_safe {P A F : Finset ℕ} {b E lo : ℕ}
    (hP : Admissible P) (hM : StateMatch P A F b E lo)
    (hBelow : abundance P<gapTarget)
    (hCheck : scoreNum E<scoreDen b F → scoreNum E<2^128*(scoreDen b F-scoreNum E)) :
    abundance A<gapLower := by
  have hA := (abundance_mono hM.isPrefix.subset).trans_lt hBelow
  exact (prefix_below_gap hP hM.isPrefix hM.twos hA).mpr
    (hCheck ((prefix_below_target hP hM.isPrefix hM.twos).mp hA))

/-- A cutoff covers large residual completions. Every remaining completion
continues along an enumerated genuine next-prime option. -/
theorem cut_completes_or_steps {σ : Type} {P A : Finset ℕ} {cut : ℕ}
    {children : List σ} {matching : Finset ℕ → σ → Prop}
    (hA : A⊆P) (hSelf : abundance A<gapLower)
    (hFar : (P \ A).Nonempty → (∀ q∈P \ A, cut<q) → abundance P<gapLower)
    (hChildren : ∀ q∈P \ A, (∀ r∈P \ A, q≤r) → q≤cut →
      ∃ s∈children, matching (insert q A) s) :
    abundance P<gapLower ∨ ∃ q∈P \ A, ∃ s∈children, matching (insert q A) s := by
  classical
  let T := P \ A
  by_cases hT : T.Nonempty
  · let q := T.min' hT
    have hq : q∈T := Finset.min'_mem T hT
    have hleast : ∀ r∈T, q≤r := fun r hr => Finset.min'_le T r hr
    by_cases hle : q≤cut
    · exact Or.inr ⟨q,hq,hChildren q hq hleast hle⟩
    · exact Or.inl (hFar hT (fun r hr => (Nat.lt_of_not_ge hle).trans_le (hleast r hr)))
  · have he : P \ A=∅ := Finset.not_nonempty_iff_eq_empty.mp hT
    have hEq : P=A := Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp he) hA
    exact Or.inl (hEq.symm ▸ hSelf)

/-- A finite certificate driver. A validated guide returns exactly the list
of child states that must still be checked at its current cutoff. The guide
may compute that list or read it from separately verified certificate data. -/
def checkSearch {σ : Type} (guide : σ → Option (List σ)) : ℕ → σ → Bool
  | 0, _ => false
  | fuel+1, s =>
    match guide s with
    | none => false
    | some children => children.all (checkSearch guide fuel)

theorem checkSearch_sound {σ : Type} {P : Finset ℕ}
    (guide : σ → Option (List σ)) (matching : Finset ℕ → σ → Prop)
    (hLocal : ∀ A s children, matching A s → guide s=some children →
      abundance P<gapLower ∨ ∃ q∈P \ A, ∃ t∈children, matching (insert q A) t)
    (fuel : ℕ) {A : Finset ℕ} {s : σ}
    (hMatch : matching A s) (hCheck : checkSearch guide fuel s=true) :
    abundance P<gapLower := by
  induction fuel generalizing A s with
  | zero => simp [checkSearch] at hCheck
  | succ fuel ih =>
    cases hGuide : guide s with
    | none => simp [checkSearch,hGuide] at hCheck
    | some children =>
      have hall : children.all (checkSearch guide fuel) = true := by
        simpa only [checkSearch,hGuide] using hCheck
      rcases hLocal A s children hMatch hGuide with hdone | ⟨q,_,t,ht,hnext⟩
      · exact hdone
      · exact ih hnext (List.all_eq_true.mp hall t ht)

end E1052OddGap


namespace E1052OddGap

open scoped BigOperators

def labelOwner (U : Finset ℕ) : ℕ :=
  if h : U.Nonempty then U.min' h else 0

theorem labelOwner_mem {U : Finset ℕ} (h : U.Nonempty) : labelOwner U∈U := by
  rw [labelOwner,dif_pos h]
  exact U.min'_mem h

/-- For pairwise disjoint nonempty masks, at most one selected endpoint
can use each least-label bucket. -/
theorem owner_bucket_product {T F : Finset ℕ} {mask : ℕ→Finset ℕ}
    {g cap : ℕ→ℚ}
    (hDisj : (T : Set ℕ).PairwiseDisjoint mask)
    (hMask : ∀ q∈T,(mask q).Nonempty ∧ mask q⊆F)
    (hg : ∀ q∈T,0≤g q)
    (hC : ∀ v∈F,1≤cap v)
    (hG : ∀ q∈T,g q≤cap (labelOwner (mask q))) :
    (∏ q∈T,g q) ≤ ∏ v∈F,cap v := by
  let label := fun q => labelOwner (mask q)
  have hm (q : ℕ) (hq : q∈T) : label q∈mask q :=
    labelOwner_mem (hMask q hq).1
  have hInj : Set.InjOn label T := by
    intro p hp q hq he
    by_contra hne
    exact Finset.disjoint_left.mp (hDisj hp hq hne) (hm p hp) (he.symm ▸ hm q hq)
  have hSub : T.image label ⊆ F := by
    intro v hv
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hv
    exact (hMask q hq).2 (hm q hq)
  calc
    _ ≤ ∏ q∈T,cap (label q) := Finset.prod_le_prod hg hG
    _ = ∏ v∈T.image label,cap v := (Finset.prod_image hInj).symm
    _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le hSub
      (fun v hv => zero_le_one.trans (hC v (hSub hv)))
      (fun v hv _ => hC v hv)

/-- Split any allowable paid selection into least-label buckets and a
three-only selection. The latter may use the full remaining three-budget. -/
theorem bucket_three_upper {T F : Finset ℕ} {mask : ℕ→Finset ℕ}
    {j : ℕ→ℕ} {g cap : ℕ→ℚ} {b : ℕ} {W3 : ℚ}
    (hDisj : (T : Set ℕ).PairwiseDisjoint mask)
    (hMask : ∀ q∈T,mask q⊆F) (hBudget : (∑ q∈T,j q)≤b)
    (hg : ∀ q∈T,0≤g q) (hC : ∀ v∈F,1≤cap v)
    (hTagged : ∀ q∈T,(mask q).Nonempty → g q≤cap (labelOwner (mask q)))
    (hThree : ∀ U : Finset ℕ,U⊆T → (∀ q∈U,mask q=∅) →
      (∑ q∈U,j q)≤b → (∏ q∈U,g q)≤W3) :
    (∏ q∈T,g q) ≤ (∏ v∈F,cap v)*W3 := by
  let tagged := T.filter (fun q => (mask q).Nonempty)
  let solo := T.filter (fun q => ¬(mask q).Nonempty)
  have ht : tagged⊆T := Finset.filter_subset _ _
  have hs : solo⊆T := Finset.filter_subset _ _
  have htMember (q : ℕ) (hq : q∈tagged) : (mask q).Nonempty :=
    (Finset.mem_filter.mp hq).2
  have htBound : (∏ q∈tagged,g q) ≤ ∏ v∈F,cap v :=
    owner_bucket_product
      (fun _ hx _ hy hne => hDisj (ht hx) (ht hy) hne)
      (fun q hq => ⟨htMember q hq,hMask q (ht hq)⟩)
      (fun q hq => hg q (ht hq)) hC (fun q hq => hTagged q (ht hq) (htMember q hq))
  have hsBudget : (∑ q∈solo,j q)≤b :=
    (Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.zero_le _)).trans hBudget
  have hsBound := hThree solo hs
    (fun q hq => Finset.not_nonempty_iff_eq_empty.mp (Finset.mem_filter.mp hq).2) hsBudget
  have hs0 : 0≤∏ q∈solo,g q := Finset.prod_nonneg (fun q hq => hg q (hs hq))
  have hcap0 : 0≤∏ v∈F,cap v :=
    Finset.prod_nonneg (fun v hv => zero_le_one.trans (hC v hv))
  calc
    _ = (∏ q∈tagged,g q)*(∏ q∈solo,g q) :=
      (Finset.prod_filter_mul_prod_filter_not T (fun q => (mask q).Nonempty) g).symm
    _ ≤ _ := mul_le_mul htBound hsBound hs0 hcap0

end E1052OddGap


namespace E1052OddGap

open scoped BigOperators

def smallLabels : Finset ℕ := {3,5,7,11,13}

/-- Unavailable small labels at a short endpoint in the odd row. -/
def blockedLabels (F banned U : Finset ℕ) (b j lo : ℕ) : Finset ℕ :=
  smallLabels.filter fun v =>
    (v=3 ∧ j=b) ∨ (3<v ∧ (v∈banned ∨ (v<lo ∧ v∉F) ∨ v∈U))

private theorem smallLabel_prime {v : ℕ} (hv : v ∈ smallLabels) : v.Prime := by
  simp only [smallLabels,Finset.mem_insert,Finset.mem_singleton] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl <;> decide

theorem three_exhausted {P A F : Finset ℕ} {b r q : ℕ}
    (hP : Admissible P) (hI : Prefix P A F b)
    (hr : r∈P \ A) (hq : q∈P \ A) (hneq : q≠r)
    (hspent : (r+1).factorization 3=b) : ¬3∣q+1 := by
  obtain ⟨hrP,hrA⟩ := Finset.mem_sdiff.mp hr
  obtain ⟨hqP,hqA⟩ := Finset.mem_sdiff.mp hq
  have hpair : ({r,q}:Finset ℕ) ⊆ P :=
    Finset.insert_subset hrP (Finset.singleton_subset_iff.mpr hqP)
  have hdisj : Disjoint ({r,q}:Finset ℕ) A := by
    apply Finset.disjoint_left.mpr
    simp only [Finset.mem_insert,Finset.mem_singleton]
    rintro x (rfl|rfl)
    · exact hrA
    · exact hqA
  have hsum := residual_three_le hP hI hpair hdisj
  rw [totalVal,Finset.sum_pair hneq.symm,hspent] at hsum
  intro hd
  have hpos : 0 < (q+1).factorization 3 :=
    (show Nat.Prime 3 from by decide).factorization_pos_of_dvd (Nat.succ_ne_zero q) hd
  omega

theorem unavailable_label {P A F banned : Finset ℕ} {b lo r q v : ℕ}
    (hP : Admissible P) (hI : Prefix P A F b)
    (hBan : ∀ v∈banned, v∉P) (hLo : ∀ q∈P \ A, lo≤q)
    (hr : r∈P \ A) (hq : q∈P \ A) (hneq : q≠r)
    (hv : v.Prime) (hv3 : 3<v)
    (hNo : v∈banned ∨ (v<lo ∧ v∉F) ∨ v∈shiftMask r) :
    ¬v∣q+1 := by
  intro hd
  obtain ⟨hqP,hqA⟩ := Finset.mem_sdiff.mp hq
  have hvP := (shift_label hP hqP hv hv3 hd).1
  have hmask := mem_shiftMask.mpr ⟨hv,hv3,hd⟩
  rcases hNo with hBan'|⟨hLt,hNot⟩|hUsed
  · exact hBan v hBan' hvP
  · have hvA : v∈A := by
      by_contra hnv
      exact (Nat.not_le_of_lt hLt) (hLo v (Finset.mem_sdiff.mpr ⟨hvP,hnv⟩))
    exact hNot (residual_label_unused hP hI hqP hqA hvA hmask)
  · have hEach := shiftMasks_disjoint hP (show P⊆P from Finset.Subset.rfl)
    exact Finset.disjoint_left.mp (hEach hqP (Finset.mem_sdiff.mp hr).1 hneq) hmask hUsed

/-- The actual upward multiplier cannot repeat its child or any of the
small labels already unavailable at the path's terminal. -/
theorem physical_multiplier_mask {P A F banned : Finset ℕ} {b lo r p q m : ℕ}
    (hP : Admissible P) (hI : Prefix P A F b)
    (hBan : ∀ v∈banned,v∉P) (hLo : ∀ v∈P \ A,lo≤v)
    (hr : r∈P \ A) (hp : p∈P \ A) (hq : q∈P \ A)
    (hneq : q≠r) (hMul : q+1=m*p) :
    ¬p∣m ∧
      ∀ v∈blockedLabels F banned (shiftMask r) b ((r+1).factorization 3) lo, ¬v∣m := by
  obtain ⟨hpP,_⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨hqP,_⟩ := Finset.mem_sdiff.mp hq
  have hpp := (hP.primes p hpP).1
  have hp3 := (hP.primes p hpP).2
  have hpd : p∣q+1 := by
    rw [hMul]
    exact dvd_mul_left _ _
  have hval := (shift_label hP hqP hpp hp3 hpd).2
  constructor
  · intro hd
    have hs : p^2∣q+1 := by
      rw [hMul,pow_two,mul_comm m p]
      exact mul_dvd_mul_left p hd
    have hge : 2 ≤ (q+1).factorization p :=
      (hpp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero q)).mp hs
    omega
  · intro v hv hd
    have hwhole : v∣q+1 := by
      rw [hMul]
      exact dvd_mul_of_dvd_left hd _
    obtain ⟨hvSmall,hBlock⟩ := Finset.mem_filter.mp hv
    rcases hBlock with ⟨rfl,hex⟩|⟨hv3,hNo⟩
    · exact three_exhausted hP hI hr hq hneq hex hwhole
    · exact unavailable_label hP hI hBan hLo hr hq hneq
        (smallLabel_prime hvSmall) hv3 hNo hwhole

end E1052OddGap


namespace E1052GapCert

open scoped BigOperators

structure GapOption where
  p : ℕ
  twos : ℕ
  threes : ℕ
  mask : ℕ
  deriving DecidableEq, Repr

/-- Drop those free labels whose bit, starting at the low bit, is set. -/
def eraseMask : List ℕ → ℕ → List ℕ
  | [], _ => []
  | a::xs, m =>
    if m % 2 = 0 then a :: eraseMask xs (m/2) else eraseMask xs (m/2)

/-- Read the selected free labels in the same order. -/
def selectMask : List ℕ → ℕ → List ℕ
  | [], _ => []
  | a::xs, m =>
    if m % 2 = 0 then selectMask xs (m/2) else a :: selectMask xs (m/2)

def maskPopcount (free : List ℕ) (m : ℕ) : ℕ := (selectMask free m).length

@[simp] theorem eraseMask_even (a m : ℕ) (xs : List ℕ) :
    eraseMask (a::xs) (2*m) = a :: eraseMask xs m := by
  simp [eraseMask,show (2*m)%2=0 by omega,show (2*m)/2=m by omega]

@[simp] theorem eraseMask_odd (a m : ℕ) (xs : List ℕ) :
    eraseMask (a::xs) (2*m+1) = eraseMask xs m := by
  simp [eraseMask,show (2*m+1)%2=1 by omega,show (2*m+1)/2=m by omega]

@[simp] theorem selectMask_even (a m : ℕ) (xs : List ℕ) :
    selectMask (a::xs) (2*m) = selectMask xs m := by
  simp [selectMask,show (2*m)%2=0 by omega,show (2*m)/2=m by omega]

@[simp] theorem selectMask_odd (a m : ℕ) (xs : List ℕ) :
    selectMask (a::xs) (2*m+1) = a :: selectMask xs m := by
  simp [selectMask,show (2*m+1)%2=1 by omega,show (2*m+1)/2=m by omega]

theorem getElem_mem_selectMask {free : List ℕ} {m i : ℕ} (hi : i < free.length)
    (ht : m.testBit i = true) : free[i] ∈ selectMask free m := by
  induction free generalizing m i with
  | nil => simp at hi
  | cons a xs ih =>
    cases i with
    | zero =>
      have hm := Nat.mod_two_eq_one_iff_testBit_zero.mpr ht
      simp [selectMask,hm]
    | succ i =>
      have hi' : i < xs.length := by simpa using hi
      have ht' : (m/2).testBit i = true := by simpa only [Nat.testBit_succ] using ht
      have hx := ih hi' ht'
      by_cases hm : m%2=0 <;> simp [selectMask,hm,hx]

theorem masks_disjoint {free : List ℕ} {m n : ℕ} (hm : m < 2^free.length)
    (hdis : Disjoint (selectMask free m).toFinset (selectMask free n).toFinset) :
    m &&& n = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases hi : i < free.length
  · cases hb : m.testBit i
    · simp
    cases hc : n.testBit i
    · simp
    exfalso
    exact (Finset.disjoint_left.mp hdis (List.mem_toFinset.mpr (getElem_mem_selectMask hi hb))
      (List.mem_toFinset.mpr (getElem_mem_selectMask hi hc)))
  · have hle := Nat.pow_le_pow_right (n:=2) (by decide) (show free.length ≤ i by omega)
    simp [Nat.testBit_lt_two_pow (hm.trans_le hle)]

/-- Enumerate the product and low-bit mask of each allowable subset. The
recursive budget discards the entire containing branch when a factor is
too large. -/
def productMasks : List ℕ → ℕ → List (ℕ × ℕ)
  | [], budget => if 1 ≤ budget then [(1,0)] else []
  | a::xs, budget =>
    ((productMasks xs budget).map (fun v => (v.1,2*v.2))) ++
    (if 0 < a ∧ a ≤ budget then
      (productMasks xs (budget/a)).map (fun v => (a*v.1,2*v.2+1))
    else [])

theorem productMasks_complete {free : List ℕ} {U : Finset ℕ} {budget : ℕ}
    (hDup : free.Nodup) (hU : U ⊆ free.toFinset)
    (hPos : 0 < ∏ r ∈ U,r) (hBudget : (∏ r ∈ U,r) ≤ budget) :
    ∃ m : ℕ, ((∏ r ∈ U,r),m) ∈ productMasks free budget ∧
      (selectMask free m).toFinset = U ∧
      (eraseMask free m).toFinset = free.toFinset \ U ∧
      maskPopcount free m = U.card ∧ m < 2^free.length := by
  induction free generalizing U budget with
  | nil =>
    have hE : U = ∅ := by simpa using hU
    subst U
    have hb : 1 ≤ budget := by simpa using hBudget
    exact ⟨0,by simp [productMasks,hb,selectMask,eraseMask,maskPopcount]⟩
  | cons a xs ih =>
    obtain ⟨haX,hXS⟩ := List.nodup_cons.mp hDup
    by_cases haU : a ∈ U
    · let V := U.erase a
      have hV : V ⊆ xs.toFinset := by
        intro r hr
        have hne := Finset.ne_of_mem_erase hr
        have hm := hU (Finset.mem_of_mem_erase hr)
        simpa [List.toFinset_cons,hne] using hm
      have hEq : a * (∏ r ∈ V,r) = ∏ r ∈ U,r := Finset.mul_prod_erase U id haU
      have ha : 0 < a := by
        by_contra! h
        have e : a = 0 := by omega
        simp [e] at hEq
        omega
      have hVpos : 0 < ∏ r ∈ V,r := by
        by_contra! h
        have e : (∏ r ∈ V,r) = 0 := by omega
        simp [e] at hEq
        omega
      have hvb : (∏ r ∈ V,r) ≤ budget/a :=
        (Nat.le_div_iff_mul_le ha).mpr (by simpa [mul_comm] using hEq.trans_le hBudget)
      have hab : a ≤ budget := by
        calc
          a = a*1 := (mul_one _).symm
          _ ≤ a*(∏ r ∈ V,r) := Nat.mul_le_mul_left _ hVpos
          _ = _ := hEq
          _ ≤ _ := hBudget
      obtain ⟨m,hm,hSelect,hErase,hCount,hMask⟩ := ih hXS hV hVpos hvb
      refine ⟨2*m+1,?_,?_,?_,?_,?_⟩
      · have htake : 0 < a ∧ a ≤ budget := ⟨ha,hab⟩
        simp only [productMasks,List.mem_append,if_pos htake,List.mem_map]
        exact Or.inr ⟨_,hm,by simp [hEq]⟩
      · simp [hSelect,V,haU]
      · rw [eraseMask_odd,hErase,List.toFinset_cons]
        ext r
        simp only [Finset.mem_sdiff,Finset.mem_insert,Finset.mem_erase,V]
        by_cases h : r = a
        · subst r
          simp [haX,haU]
        · simp [h]
      · have hcard := Finset.card_erase_of_mem haU
        have hUpos := Finset.card_pos.mpr ⟨a,haU⟩
        simp only [maskPopcount,selectMask_odd,List.length_cons] at hCount ⊢
        change (selectMask xs m).length = (U.erase a).card at hCount
        omega
      · simp only [List.length_cons,pow_succ]
        omega
    · have hV : U ⊆ xs.toFinset := by
        intro r hr
        have hne : r ≠ a := fun he => haU (he ▸ hr)
        simpa [List.toFinset_cons,hne] using hU hr
      obtain ⟨m,hm,hSelect,hErase,hCount,hMask⟩ := ih hXS hV hPos hBudget
      refine ⟨2*m,?_,?_,?_,?_,?_⟩
      · simp only [productMasks,List.mem_append,List.mem_map]
        exact Or.inl ⟨_,hm,rfl⟩
      · simpa using hSelect
      · rw [eraseMask_even,List.toFinset_cons,hErase,List.toFinset_cons]
        ext r
        simp only [Finset.mem_insert,Finset.mem_sdiff]
        by_cases h : r = a
        · subst r
          simp [haU]
        · simp [h]
      · simpa [maskPopcount] using hCount
      · simp only [List.length_cons,pow_succ]
        omega

def firstTwos (g lo : ℕ) : ℕ :=
  let t := max 1 ((lo+1)/g).log2
  if lo+1 ≤ 2^t*g then t else t+1

def lastTwos (g hi : ℕ) : ℕ := ((hi+1)/g).log2

private theorem firstTwos_le {g lo k : ℕ} (hk : 1 ≤ k)
    (hlo : lo+1 ≤ 2^k*g) : firstTwos g lo ≤ k := by
  let v := (lo+1)/g
  have hv : v ≤ 2^k := Nat.div_le_of_le_mul (by simpa [mul_comm] using hlo)
  have hvLog : v.log2 ≤ k := by
    by_cases h : v = 0
    · simp [h]
    · have hPow : 2^k < 2^(k+1) := by
        rw [pow_succ]
        have : 0 < 2^k := by positivity
        omega
      have := (Nat.log2_lt h).mpr (hv.trans_lt hPow)
      omega
  let t := max 1 v.log2
  have ht : t ≤ k := max_le hk hvLog
  change (if lo+1 ≤ 2^t*g then t else t+1) ≤ k
  split_ifs with h
  · exact ht
  · have hNe : t ≠ k := by
      intro he
      exact h (by simpa [he] using hlo)
    omega

private theorem le_lastTwos {g hi k : ℕ} (hg : 0 < g)
    (hhi : 2^k*g ≤ hi+1) : k ≤ lastTwos g hi := by
  have h := (Nat.le_div_iff_mul_le hg).mpr hhi
  have hne : (hi+1)/g ≠ 0 := (lt_of_lt_of_le (by positivity : 0 < 2^k) h).ne'
  exact (Nat.le_log2 hne).mpr h

private def optionAt (may : ℕ → Bool) (lo hi g j m k : ℕ) : Option GapOption :=
  let q := 2^k*g-1
  if decide (lo ≤ q ∧ q ≤ hi ∧ q ≠ 23 ∧ q ≠ 137 ∧ q ≠ 547) && may q
  then some ⟨q,k,j,m⟩ else none

def options (may : ℕ → Bool) (free : List ℕ) (b lo hi : ℕ) : List GapOption :=
  (productMasks free ((hi+1)/2)).flatMap fun v =>
    (List.range (b+1)).flatMap fun j =>
      let g := 3^j*v.1
      let first := firstTwos g lo
      let stop := lastTwos g hi
      (List.range (stop+1-first)).filterMap (fun i => optionAt may lo hi g j v.2 (first+i))

theorem options_complete {may : ℕ → Bool} {free : List ℕ} {U : Finset ℕ}
    {b lo hi q k j : ℕ} (hDup : free.Nodup) (hU : U ⊆ free.toFinset)
    (hk : 1 ≤ k) (hj : j ≤ b) (hEq : q+1 = 2^k*3^j*(∏ r ∈ U,r))
    (hlo : lo ≤ q) (hhi : q ≤ hi) (h23 : q ≠ 23) (h137 : q ≠ 137)
    (h547 : q ≠ 547) (hMay : may q = true) :
    ∃ m, (⟨q,k,j,m⟩ : GapOption) ∈ options may free b lo hi ∧
      (selectMask free m).toFinset = U ∧
      (eraseMask free m).toFinset = free.toFinset \ U ∧
      maskPopcount free m = U.card ∧ m < 2^free.length := by
  let u := ∏ r ∈ U,r
  let g := 3^j*u
  have hEq' : q+1 = 2^k*g := by simpa only [g,u,mul_assoc] using hEq
  have hu : 0 < u := by
    by_contra! h
    have e : u = 0 := by omega
    simp [g,e] at hEq'
  have hg : 0 < g := Nat.mul_pos (by positivity) hu
  have hug : u ≤ g := by
    have hpw : 1 ≤ 3^j := Nat.one_le_pow j 3 (by decide)
    simpa [g] using Nat.mul_le_mul_right u hpw
  have hpow : 2 ≤ 2^k := by
    simpa using Nat.pow_le_pow_right (n:=2) (by decide) hk
  have huBound : u ≤ (hi+1)/2 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
    calc
      u*2 = 2*u := mul_comm _ _
      _ ≤ 2*g := Nat.mul_le_mul_left _ hug
      _ ≤ 2^k*g := Nat.mul_le_mul_right _ hpow
      _ = q+1 := hEq'.symm
      _ ≤ hi+1 := by omega
  obtain ⟨m,hm,hSelect,hErase,hCount,hMask⟩ := productMasks_complete hDup hU hu huBound
  refine ⟨m,?_,hSelect,hErase,hCount,hMask⟩
  unfold options
  apply List.mem_flatMap.mpr
  refine ⟨(u,m),hm,List.mem_flatMap.mpr ?_⟩
  refine ⟨j,List.mem_range.mpr (by omega),List.mem_filterMap.mpr ?_⟩
  have hfirst : firstTwos g lo ≤ k := firstTwos_le hk (by omega)
  have hlast : k ≤ lastTwos g hi := le_lastTwos hg (by omega)
  have hmem : k-firstTwos g lo ∈ List.range (lastTwos g hi+1-firstTwos g lo) :=
    List.mem_range.mpr (by omega)
  refine ⟨k-firstTwos g lo,hmem,?_⟩
  have hke : firstTwos g lo + (k-firstTwos g lo) = k := by omega
  have hqe : 2^k*g-1 = q := by omega
  change optionAt may lo hi g j m _ = some ⟨q,k,j,m⟩
  rw [hke]
  simp [optionAt,hqe,hlo,hhi,h23,h137,h547,hMay]

end E1052GapCert



/-! Fixed-point numerator arithmetic for Dolcruz's finite odd-row proof.
All abundance and path bounds round upward, with `scale` as denominator. -/
namespace E1052GapCert

def scale : Nat := 2^192

def roundUp (n d : Nat) : Nat := (n+d-1)/d

def geo (p : Nat) : Nat := roundUp ((p+1)*scale) (p-1)

def scaledMul (x y : Nat) : Nat := roundUp (x*y) scale

/-- Positive-even multiplier index `k` represents multiplier `2*k`. -/
def maxAt (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => max (maxAt f k) (f (k+1))

/-- `forbidden` is the product of the unavailable small labels 3,5,7,11,13. -/
def pathWeight (may : Nat → Bool) (forbidden : Nat) : Nat → Nat → Nat
  | 0, p => geo p
  | d+1, p =>
    let jump := geo (30*p-1)
    let small := maxAt (fun k =>
      let m := 2*k
      let q := m*p-1
      if m%p != 0 && m.gcd forbidden == 1 && may q then
        pathWeight may forbidden d q
      else 0) 14
    roundUp ((p+1)*max jump small) p

/-- Upper bound for the gain relative to spending `cost` units at the far cutoff. -/
def relativeGain (w B cost : Nat) : Nat :=
  roundUp (w*(B-1)^cost) ((B+1)^cost)

end E1052GapCert

namespace E1052GapCert

open E1052ThickPaths

def val (w : ℕ) : ℚ := (w:ℚ)/scale

theorem scale_pos : 0 < (scale:ℚ) := by decide

theorem roundUp_bound {n d : ℕ} (hd : 0 < d) : n ≤ d*roundUp n d :=
  (ceilDiv_le_iff_le_mul hd).mp (le_refl (roundUp n d))

theorem val_mono {x y : ℕ} (h : x ≤ y) : val x ≤ val y :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) scale_pos.le

theorem roundUp_sound {n d : ℕ} (hd : 0 < d) : (n:ℚ)/d ≤ (roundUp n d:ℚ) := by
  apply (div_le_iff₀ (by exact_mod_cast hd : 0 < (d:ℚ))).mpr
  rw [mul_comm]
  exact_mod_cast roundUp_bound (n:=n) hd

theorem scaledMul_sound (x y : ℕ) : val x * val y ≤ val (scaledMul x y) := by
  have h := roundUp_sound (n:=x*y) (d:=scale) (by decide)
  unfold val scaledMul
  push_cast at h
  calc
    _ = ((x:ℚ)*y/scale)/scale := by ring
    _ ≤ _ := div_le_div_of_nonneg_right h scale_pos.le

theorem geo_sound {p : ℕ} (hp : 2 ≤ p) : 1+2/((p:ℚ)-1) ≤ val (geo p) := by
  have h := roundUp_sound (n:=(p+1)*scale) (d:=p-1) (by omega)
  have hp' : (2:ℚ) ≤ p := by exact_mod_cast hp
  rw [Nat.cast_sub (by omega : 1 ≤ p)] at h
  push_cast at h
  unfold val geo
  have hp1 : (p:ℚ)-1 ≠ 0 := by linarith
  calc
    _ = (((p:ℚ)+1)*scale/((p:ℚ)-1))/scale := by
      field_simp [hp1,ne_of_gt scale_pos] <;> ring
    _ ≤ _ := div_le_div_of_nonneg_right h scale_pos.le

theorem geo_at_le {p q : ℕ} (hp : 2 ≤ p) (h : p ≤ q) :
    1+2/((q:ℚ)-1) ≤ val (geo p) := by
  have hp' : (2:ℚ) ≤ p := by exact_mod_cast hp
  have h' : (p:ℚ) ≤ q := by exact_mod_cast h
  refine le_trans (b:=1+2/((p:ℚ)-1)) ?_ (geo_sound hp)
  exact add_le_add_right (div_le_div_of_nonneg_left (by decide) (by linarith) (by linarith)) 1

private theorem le_maxAt {f : ℕ → ℕ} {i n : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ n) : f i ≤ maxAt f n := by
  induction n with
  | zero => omega
  | succ n ih =>
    obtain hl|he := lt_or_eq_of_le h2
    · exact (ih (by omega)).trans (le_max_left _ _)
    · subst i; exact le_max_right _ _

def WeightEdge (may : ℕ → Bool) (forbidden p q : ℕ) : Prop :=
  ∃ m, 2 ≤ m ∧ Even m ∧ q+1=m*p ∧
    (30 ≤ m ∨ (m%p ≠ 0 ∧ m.gcd forbidden=1 ∧ may q=true))

private theorem weight_growth {may : ℕ → Bool} {f p q : ℕ}
    (h : WeightEdge may f p q) : 2*p ≤ q+1 := by
  obtain ⟨m,hm,_,he,_⟩ := h
  exact he ▸ Nat.mul_le_mul_right p hm

private theorem step_val {p u : ℕ} (hp : 0 < p) :
    (1+1/(p:ℚ))*val u ≤ val (roundUp ((p+1)*u) p) := by
  have hn := roundUp_sound (n:=(p+1)*u) (d:=p) hp
  have hp' : (0:ℚ) < p := by exact_mod_cast hp
  unfold val
  push_cast at hn
  calc
    _ = ((((p:ℚ)+1)*u)/p)/scale := by
      field_simp [ne_of_gt hp',ne_of_gt scale_pos] <;> ring
    _ ≤ _ := div_le_div_of_nonneg_right hn scale_pos.le

theorem weight_path {may : ℕ → Bool} {forbidden : ℕ} (depth : ℕ) {r : ℕ} {xs : List ℕ}
    (hr : 2 ≤ r) (hpath : List.IsChain (WeightEdge may forbidden) (r::xs)) :
    pathAbundance r xs ≤ val (pathWeight may forbidden depth r) := by
  induction depth generalizing r xs with
  | zero =>
    exact (geometry_cap hr (hpath.imp (fun _ _ h => weight_growth h))).trans (geo_sound hr)
  | succ d ih =>
    unfold pathWeight
    refine le_trans ?_ (step_val (by omega : 0 < r))
    cases xs with
    | nil =>
      simp only [pathAbundance,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
      apply le_mul_of_one_le_right (by positivity)
      refine le_trans ?_ (val_mono (le_max_left _ _))
      have hj : 2 ≤ 30*r-1 := by omega
      have hh : (2:ℚ) ≤ (30*r-1:ℕ) := by exact_mod_cast hj
      have hnonneg : (0:ℚ) ≤ 2/(((30*r-1:ℕ):ℚ)-1) :=
        div_nonneg (by norm_num) (by linarith)
      exact (le_add_of_nonneg_right hnonneg).trans (geo_sound hj)
    | cons q ys =>
      obtain ⟨he,ht⟩ := List.isChain_cons_cons.mp hpath
      obtain ⟨m,hm,hme,hq,hmcase⟩ := he
      have hqlo : 2 ≤ q := by nlinarith
      simp only [pathAbundance,List.map_cons,List.prod_cons]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      change pathAbundance q ys ≤ _
      rcases hmcase with hlarge|⟨hmod,hgcd,hmay⟩
      · have hc : 30*r-1 ≤ q := by have h' := Nat.mul_le_mul_right r hlarge; omega
        exact (geometry_cap hqlo (ht.imp (fun _ _ h => weight_growth h))).trans
          ((geo_at_le (by omega : 2 ≤ 30*r-1) hc).trans (val_mono (le_max_left _ _)))
      · by_cases hb : 30 ≤ m
        · have hc : 30*r-1 ≤ q := by have h' := Nat.mul_le_mul_right r hb; omega
          exact (geometry_cap hqlo (ht.imp (fun _ _ h => weight_growth h))).trans
            ((geo_at_le (by omega : 2 ≤ 30*r-1) hc).trans (val_mono (le_max_left _ _)))
        · obtain ⟨k,hk⟩ := hme
          have hem : m=2*k := by omega
          have hq' : m*r-1=q := by omega
          have hsel := @le_maxAt (fun k =>
            let m := 2*k
            let q := m*r-1
            if m%r != 0 && m.gcd forbidden == 1 && may q then pathWeight may forbidden d q else 0)
            k 14 (by omega) (by omega)
          simp only [← hem,hq',bne_iff_ne.mpr hmod,beq_iff_eq.mpr hgcd,hmay,
            Bool.true_and,if_true] at hsel
          exact (ih hqlo ht).trans (val_mono (hsel.trans (le_max_right _ _)))

end E1052GapCert

namespace E1052GapCert

/-- Weighted candidate summaries. The label is the first spent free prime, or
zero when only 3-adic budget is spent. -/
structure Weighted where
  prime : ℕ
  owner : ℕ
  threes : ℕ
  gain : ℕ
  deriving Repr, DecidableEq

def smallLabels : List ℕ := [3,5,7,11,13]

def blockFactor (free spent : List ℕ) (b j lo : ℕ) : ℕ :=
  (smallLabels.filter fun v =>
    (v==3 && j==b) || (3<v && ((v<lo && !(free.contains v)) || spent.contains v))).prod

/-- The banned primes 23,137,547 are all above the small multiplier labels. -/
def weightOption (may : ℕ → Bool) (free : List ℕ) (b lo B depth : ℕ) (o : GapOption) : Weighted :=
  let spent := selectMask free o.mask
  let c := spent.length+o.threes
  let w := pathWeight may (blockFactor free spent b o.threes lo) depth o.p
  ⟨o.p,spent.min?.getD 0,o.threes,relativeGain w B c⟩

def capSelector (select : Weighted → Bool) : List Weighted → ℕ
  | [] => scale
  | x::xs => max (if select x then x.gain else scale) (capSelector select xs)

def freeSelector (x : Weighted) : Bool := x.owner==0 && x.threes==0

def freeFactors : List Weighted → ℕ
  | [] => scale
  | x::xs => if freeSelector x then scaledMul (max scale x.gain) (freeFactors xs) else freeFactors xs

def multiplyCaps (f : ℕ → ℕ) : List ℕ → ℕ
  | [] => scale
  | x::xs => scaledMul (f x) (multiplyCaps f xs)

/-- The largest product obtained by spending at most `fuel` positive charges
with total cost at most `budget`. Repetitions enlarge the possible products. -/
def threeCap (atCharge : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => scale
  | fuel+1, budget => max scale (maxAt (fun j =>
      scaledMul (atCharge j) (threeCap atCharge fuel (budget-j))) budget)

def labelCap (opts : List Weighted) (label : ℕ) : ℕ :=
  capSelector (fun w => w.owner==label) opts

def byThree (opts : List Weighted) (j : ℕ) : ℕ :=
  capSelector (fun w => w.owner==0 && w.threes==j) opts

def packingCap (free : List ℕ) (budget : ℕ) (opts : List Weighted) : ℕ :=
  scaledMul (freeFactors opts)
    (scaledMul (multiplyCaps (labelCap opts) free) (threeCap (byThree opts) budget budget))

end E1052GapCert

namespace E1052GapCert

open scoped BigOperators

private theorem val_scale : val scale = 1 := div_self scale_pos.ne'
private theorem val_nonneg (x : ℕ) : 0 ≤ val x := div_nonneg (by positivity) scale_pos.le

theorem capSelector_base (select : Weighted → Bool) (xs : List Weighted) :
    scale≤capSelector select xs := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih => exact ih.trans (le_max_right _ _)

theorem capSelector_member {select : Weighted → Bool} {x : Weighted} {xs : List Weighted}
    (hmem : x∈xs) (hsel : select x=true) : x.gain≤capSelector select xs := by
  induction xs with
  | nil => simp at hmem
  | cons v vs ih =>
    rcases List.mem_cons.mp hmem with rfl|ht
    · simpa [capSelector,hsel] using (le_max_left x.gain (capSelector select vs))
    · exact (ih ht).trans (le_max_right _ _)

theorem multiplyCaps_bound (f : ℕ → ℕ) (xs : List ℕ) :
    (xs.map (fun i => val (f i))).prod ≤ val (multiplyCaps f xs) := by
  induction xs with
  | nil => simp [multiplyCaps,val_scale]
  | cons x xs ih =>
    simp only [List.map_cons,List.prod_cons,multiplyCaps]
    exact (mul_le_mul_of_nonneg_left ih (val_nonneg _)).trans (scaledMul_sound _ _)

private theorem le_scan {f : ℕ → ℕ} {j n : ℕ} (h : 1 ≤ j) (hle : j ≤ n) : f j ≤ maxAt f n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases he : j=n+1
    · subst j; exact le_max_right _ _
    · exact (ih (by omega)).trans (le_max_left _ _)

theorem threeCap_sound {T : Finset ℕ} {atCharge : ℕ → ℕ} {j : ℕ → ℕ} {f : ℕ → ℚ}
    {fuel budget : ℕ} (hFuel : T.card ≤ fuel) (hSum : ∑ r∈T,j r ≤ budget)
    (hPos : ∀ r∈T,1≤j r) (hNon : ∀ r∈T,0≤f r)
    (hCap : ∀ r∈T,f r ≤ val (atCharge (j r))) :
    (∏ r∈T,f r) ≤ val (threeCap atCharge fuel budget) := by
  classical
  induction fuel generalizing T budget with
  | zero =>
    have h : T=∅ := Finset.card_eq_zero.mp (by omega)
    simp [h,threeCap,val_scale]
  | succ n ih =>
    by_cases hT : T.Nonempty
    · obtain ⟨r,hr⟩ := hT
      have hnot : r∉T.erase r := Finset.notMem_erase r T
      have hins := Finset.insert_erase hr
      have hs : j r + (∑ v∈T.erase r,j v) ≤ budget := by
        simpa only [← Finset.sum_insert hnot,hins] using hSum
      have hu : T.erase r ⊆ T := Finset.erase_subset _ _
      have htail := ih (T:=T.erase r) (budget:=budget-j r)
        (by rw [Finset.card_erase_of_mem hr]; omega) (by omega)
        (fun x hx => hPos x (hu hx)) (fun x hx => hNon x (hu hx)) (fun x hx => hCap x (hu hx))
      rw [← hins,Finset.prod_insert hnot]
      refine (mul_le_mul (hCap r hr) htail (Finset.prod_nonneg fun v hv => hNon v (hu hv)) (val_nonneg _)).trans ?_
      refine (scaledMul_sound _ _).trans (val_mono ?_)
      exact (le_scan (f:=fun i => scaledMul (atCharge i) (threeCap atCharge n (budget-i)))
        (hPos r hr) (by omega)).trans (le_max_right _ _)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hT,Finset.prod_empty,← val_scale]
      exact val_mono (le_max_left _ _)

end E1052GapCert

namespace E1052GapCert

open scoped BigOperators

/-- Each selected free terminal is represented by its own option. Other
options can safely contribute factors greater than one. -/
theorem free_portion_sound {T : Finset ℕ} {items : List Weighted} {f : ℕ → ℚ}
    (hPos : ∀ r∈T,0≤f r)
    (hRep : ∀ r∈T,∃ w∈items,w.prime=r ∧ freeSelector w=true ∧ f r≤val w.gain) :
    (∏ r∈T,f r) ≤ val (freeFactors items) := by
  classical
  induction items generalizing T with
  | nil =>
    have hn : T=∅ := Finset.eq_empty_iff_forall_notMem.mpr fun r hr => by
      obtain ⟨v,hv,_⟩ := hRep r hr
      simp at hv
    simp [hn,freeFactors,val_scale]
  | cons x xs ih =>
    by_cases removable : ∀ r∈T,∃ w∈xs,w.prime=r ∧ freeSelector w=true ∧ f r≤val w.gain
    · have h := ih hPos removable
      by_cases hx : freeSelector x=true
      · rw [freeFactors,if_pos hx]
        have h1 : 1≤val (max scale x.gain) := val_scale ▸ val_mono (le_max_left _ _)
        exact h.trans ((le_mul_of_one_le_left (val_nonneg _) h1).trans (scaledMul_sound _ _))
      · simpa [freeFactors,hx] using h
    · push Not at removable
      obtain ⟨r,hr,hex⟩ := removable
      obtain ⟨v,hv,he,hvsel,hvcap⟩ := hRep r hr
      rcases List.mem_cons.mp hv with hv|hv
      · subst v
        have hrng : ∀ s∈T.erase r,∃ w∈xs,w.prime=s ∧ freeSelector w=true ∧ f s≤val w.gain := by
          intro s hs
          obtain ⟨w,hw,wkey,hwsel,hcap⟩ := hRep s (Finset.mem_of_mem_erase hs)
          have hne : w≠x := by
            rintro rfl
            exact (Finset.ne_of_mem_erase hs) (wkey.symm.trans he)
          exact ⟨w,(List.mem_cons.mp hw).resolve_left hne,wkey,hwsel,hcap⟩
        have tail := ih (fun s hs => hPos s (Finset.mem_of_mem_erase hs)) hrng
        rw [← Finset.insert_erase hr,Finset.prod_insert (Finset.notMem_erase r T),freeFactors,if_pos hvsel]
        exact (mul_le_mul (hvcap.trans (val_mono (le_max_right _ _))) tail
          (Finset.prod_nonneg fun s hs => hPos s (Finset.mem_of_mem_erase hs)) (val_nonneg _)).trans
          (scaledMul_sound _ _)
      · exact ((hex v hv he hvsel).not_ge hvcap).elim

/-- Any genuinely admissible paid selection fits in its owner buckets and the
remaining three-only budget. -/
theorem paid_portion_sound {T : Finset ℕ} {free : List ℕ} {items : List Weighted}
    {mask : ℕ → Finset ℕ} {j : ℕ → ℕ} {f : ℕ → ℚ} {b : ℕ}
    (hDup : free.Nodup) (hDisj : (T : Set ℕ).PairwiseDisjoint mask)
    (hU : ∀ r∈T,mask r ⊆ free.toFinset) (hBudget : (∑ r∈T,j r)≤b)
    (hPos : ∀ r∈T,0≤f r) (hPaid : ∀ r∈T,mask r=∅ → 1≤j r)
    (hRep : ∀ r∈T,∃ w∈items,w.owner=E1052OddGap.labelOwner (mask r) ∧
      w.threes=j r ∧ f r≤val w.gain) :
    (∏ r∈T,f r) ≤ val (scaledMul (multiplyCaps (labelCap items) free) (threeCap (byThree items) b b)) := by
  classical
  have hBucket := E1052OddGap.bucket_three_upper (cap:=fun i => val (labelCap items i))
    (W3:=val (threeCap (byThree items) b b)) hDisj hU hBudget hPos
    (fun i _ => val_scale ▸ val_mono (capSelector_base _ _))
    (fun r hr _ => by
      obtain ⟨w,hw,he,_,hc⟩ := hRep r hr
      exact hc.trans (val_mono (capSelector_member (select:=fun x => x.owner==E1052OddGap.labelOwner (mask r)) hw (beq_iff_eq.mpr he))))
    (fun U hUT hz hb => by
      have hpc : ∀ r∈U,1≤j r := fun r hr => hPaid r (hUT hr) (hz r hr)
      have hc : U.card ≤ ∑ r∈U,j r := by simpa using Finset.sum_le_sum hpc
      apply threeCap_sound (j:=j) (hc.trans hb) hb hpc (fun r hr => hPos r (hUT hr))
      intro r hr
      obtain ⟨w,hw,he,hj,hcf⟩ := hRep r (hUT hr)
      have he0 : w.owner=0 := by simpa [hz r hr,E1052OddGap.labelOwner] using he
      refine hcf.trans (val_mono (capSelector_member (select:=fun x=>x.owner==0 && x.threes==j r) hw ?_))
      simp [he0,hj])
  have hc := multiplyCaps_bound (labelCap items) free
  rw [← List.prod_toFinset _ hDup] at hc
  exact hBucket.trans ((mul_le_mul_of_nonneg_right hc (val_nonneg _)).trans (scaledMul_sound _ _))

end E1052GapCert

namespace E1052GapCert

/-- All state fields are checked through the sorted-prefix invariant. -/
structure Cursor where
  free : List ℕ
  b : ℕ
  E : ℕ
  floor : ℕ
  deriving Repr, DecidableEq

def cursorN (s : Cursor) : ℕ := 2^(s.E+7)
def cursorD (s : Cursor) : ℕ := 3^(s.b+1)*s.free.prod

def nextFloor (s : Cursor) : ℕ :=
  max s.floor (cursorN s / (cursorD s-cursorN s)+1)

def childCursor (s : Cursor) (o : GapOption) : Cursor :=
  ⟨eraseMask s.free o.mask ++ [o.p],s.b-o.threes,s.E+o.twos,o.p+1⟩

def insertOption (x : GapOption) : List GapOption → List GapOption
  | [] => [x]
  | y::ys => if x.p≤y.p then x::y::ys else y::insertOption x ys

def sortOptions : List GapOption → List GapOption
  | [] => []
  | x::xs => insertOption x (sortOptions xs)

/-- `cutIndex` is a hint. Child coverage still filters the entire complete
option list by the resulting prime cutoff. -/
def namedCut (lo B cutIndex : ℕ) (opts : List GapOption) : ℕ :=
  if cutIndex=0 then lo-1 else min B ((opts[cutIndex-1]?).map GapOption.p |>.getD B)

def packedBase (tail cap c : ℕ) : ℕ := roundUp (cap^c*tail) (scale^c)

def fixedBits : ℕ := 2^128

def gapJudge (may : ℕ → Bool) (tail : ℕ → ℕ)
    (s : Cursor) (shift cutIndex depth : ℕ) : Option (List Cursor) :=
  let N := cursorN s
  let D := cursorD s
  if D≤N then some [] else
    if fixedBits*(D-N)≤N then none else
      let lo := nextFloor s
      let B := lo*2^shift
      let i := (B+1).log2+1
      if (B < 2) ∨ (128 < i) then none else
        let opts := sortOptions (options may s.free s.b lo B)
        let cut := namedCut lo B cutIndex opts
        let far := (opts.filter (fun o => cut<o.p)).map (weightOption may s.free s.b lo B depth)
        let base := packedBase (tail i) (geo B) (s.free.length+s.b)
        let bound := scaledMul base (packingCap s.free s.b far)
        if N*(fixedBits+1)*bound < D*fixedBits*scale then
          some ((opts.filter (fun o => o.p≤cut)).map (childCursor s))
        else none

/-- Check a compressed series of local deductions on a depth-first worklist.
The two numeric hint bytes choose only the cutoff, expansion and path depth. -/
def runBlock (may : ℕ → Bool) (tail : ℕ → ℕ) : ℕ → List Cursor → ℕ → Option (List Cursor)
  | 0, states, _ => some states
  | steps+1, [], _ => none
  | steps+1, s::rest, hints =>
    let first := hints%256
    let idx := (hints/256)%256
    match gapJudge may tail s (first/4) idx (first%4) with
    | none => none
    | some todo => runBlock may tail steps (todo++rest) (hints/65536)

end E1052GapCert

namespace E1052GapCert

@[simp] theorem mem_insertOption {x y : GapOption} {xs : List GapOption} :
    x∈insertOption y xs ↔ x=y ∨ x∈xs := by
  induction xs with
  | nil => simp [insertOption]
  | cons z zs ih =>
    by_cases h : y.p≤z.p
    · simp [insertOption,h]
    · simp only [insertOption,if_neg h,List.mem_cons,ih]
      tauto

@[simp] theorem mem_sortOptions {x : GapOption} {xs : List GapOption} :
    x∈sortOptions xs ↔ x∈xs := by
  induction xs with
  | nil => simp [sortOptions]
  | cons z zs ih => simpa only [sortOptions,mem_insertOption,ih,List.mem_cons]

end E1052GapCert


/-!
# One-sided primality filter for the explicit forest-gap certificate

The twelve-base filter follows Dolcruz's exact search in desk notes
#238343–238345. It is used only in the direction proved here: every prime is
retained. The repeated-squaring routine and its proof are adapted from the
merged `proofs/oeis-a122045.lean`, through the thick-kernel certificate.
-/

namespace E1052Gap

/-- `acc * b ^ e % m` by repeated squaring; `fuel` bounds the number of bits of `e`. -/
def powModAux (m fuel : ℕ) : ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ) (fun _ _ acc => Nat.mod acc m)
    (fun _ ih b e acc => cond (Nat.beq e 0) (Nat.mod acc m)
      (ih (Nat.mod (Nat.mul b b) m) (Nat.div e 2)
        (cond (Nat.beq (Nat.mod e 2) 1) (Nat.mod (Nat.mul acc b) m) acc))) fuel

theorem beq_false {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases hb : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true hb) h

theorem beq_true {a b : ℕ} (h : a = b) : Nat.beq a b = true := by
  subst h
  exact Nat.beq_refl a

theorem powModAux_zero (m b e acc : ℕ) : powModAux m 0 b e acc = acc % m := rfl

theorem powModAux_succ (m fuel b e acc : ℕ) : powModAux m (fuel + 1) b e acc =
    if e = 0 then acc % m
    else powModAux m fuel (b * b % m) (e / 2) (if e % 2 = 1 then acc * b % m else acc) := by
  show cond (Nat.beq e 0) _ _ = _
  by_cases h0 : e = 0
  · subst h0; rfl
  · rw [beq_false h0, if_neg h0]
    show powModAux m fuel (Nat.mod (Nat.mul b b) m) (Nat.div e 2)
      (cond (Nat.beq (Nat.mod e 2) 1) (Nat.mod (Nat.mul acc b) m) acc) = _
    by_cases h2 : e % 2 = 1
    · have h2' : Nat.mod e 2 = 1 := h2
      rw [beq_true h2', if_pos h2]; rfl
    · have h2' : Nat.mod e 2 ≠ 1 := h2
      rw [beq_false h2', if_neg h2]; rfl

theorem powModAux_spec (m : ℕ) : ∀ fuel b e acc, e < 2 ^ fuel →
    powModAux m fuel b e acc = acc * b ^ e % m := by
  intro fuel
  induction fuel with
  | zero =>
    intro b e acc he
    have : e = 0 := by simpa using he
    subst this
    simp [powModAux_zero]
  | succ fuel ih =>
    intro b e acc he
    rw [powModAux_succ]
    by_cases h0 : e = 0
    · subst h0
      simp
    · have he2 : e / 2 < 2 ^ fuel := by
        rw [pow_succ] at he
        omega
      rw [if_neg h0, ih _ _ _ he2]
      have hb : (b * b % m) ^ (e / 2) ≡ b ^ (2 * (e / 2)) [MOD m] := by
        rw [pow_mul, sq]
        exact (Nat.mod_modEq _ _).pow _
      rcases Nat.mod_two_eq_zero_or_one e with hr | hr
      · rw [if_neg (by omega)]
        have he' : e = 2 * (e / 2) := by omega
        have := hb.mul_left acc
        rw [← he'] at this
        exact this
      · rw [if_pos hr]
        have he' : b ^ e = b * b ^ (2 * (e / 2)) := by
          rw [← pow_succ']
          congr 1
          omega
        have := (Nat.mod_modEq (acc * b) m).mul hb
        rw [he', ← mul_assoc]
        exact this

/-- Binary modular exponentiation, with enough recursion fuel for the exponent. -/
def powMod (b e m : ℕ) : ℕ := powModAux m (e.log2 + 1) b e 1

theorem powMod_spec (b e m : ℕ) : powMod b e m = b ^ e % m := by
  simpa [powMod] using powModAux_spec m (e.log2 + 1) b e 1 Nat.lt_log2_self

def bases : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]

theorem bases_prime {a : ℕ} (ha : a ∈ bases) : a.Prime := by
  have hall : bases.all (fun a => decide a.Prime) = true := by decide
  exact of_decide_eq_true ((List.all_eq_true.mp hall) a ha)

/-- The exact twelve-base Fermat filter, including small-prime short circuits. -/
def possible (q : ℕ) : Bool :=
  decide (2 ≤ q) && bases.all (fun a =>
    q == a || (Nat.gcd a q == 1 && powMod a (q - 1) q == 1))

theorem possible_of_prime {q : ℕ} (hp : q.Prime) : possible q = true := by
  simp only [possible, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨hp.two_le, ?_⟩
  intro a ha
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  by_cases h : q = a
  · exact Or.inl h
  · right
    have hc : a.Coprime q := (Nat.coprime_primes (bases_prime ha) hp).mpr (Ne.symm h)
    refine ⟨hc, ?_⟩
    rw [powMod_spec]
    have hm := Nat.ModEq.pow_card_sub_one_eq_one hp hc
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt hp.one_lt] using hm

end E1052Gap


namespace E1052Gap

open scoped BigOperators

/-- Full geometric path cap at a Mersenne endpoint. -/
def mersenneFactor (j : ℕ) : ℚ :=
  ((mersenne j : ℚ) + 1) / ((mersenne j : ℚ) - 1)

def windowIndices (i : ℕ) : Finset ℕ :=
  (Finset.Ico i (i + 16)).filter
    (fun j => possible j = true ∧ possible (mersenne j) = true)

/-- All exponents beyond the finite window are covered by this rational tail. -/
def farMersenneBound (k : ℕ) : ℚ :=
  ((mersenne k : ℚ) + 1) / ((mersenne k : ℚ) - 3)

def mersenneWindow (i : ℕ) : ℚ :=
  (∏ j ∈ windowIndices i, mersenneFactor j) * farMersenneBound (i + 16)

theorem mersenne_cast (j : ℕ) : (mersenne j : ℚ) = (2 : ℚ)^j - 1 := by
  rw [mersenne, Nat.cast_sub (Nat.one_le_pow j 2 (by decide))]
  norm_num

theorem mersenneFactor_eq (j : ℕ) : mersenneFactor j =
    (2 : ℚ)^j / ((2 : ℚ)^j - 2) := by
  rw [mersenneFactor, mersenne_cast]
  congr 1 <;> ring

theorem farMersenneBound_eq (k : ℕ) : farMersenneBound k =
    (2 : ℚ)^k / ((2 : ℚ)^k - 4) := by
  rw [farMersenneBound, mersenne_cast]
  congr 1 <;> ring

theorem mersenneFactor_ge_one {j : ℕ} (hj : 2 ≤ j) : 1 ≤ mersenneFactor j := by
  have hnat : 3 ≤ mersenne j := by
    simpa [mersenne] using (mersenne_le_mersenne.mpr hj)
  have hrat : (3 : ℚ) ≤ mersenne j := by exact_mod_cast hnat
  unfold mersenneFactor
  rw [le_div_iff₀ (by linarith)]
  linarith

/-- Soundness of the finite Mersenne window used in the exact gap search.
`tailBound` is the already checked Graham tail lemma from the common ancestor.
The finite Fermat filter is used only as an over-approximation of prime leaves.
-/
theorem mersenne_window_bound
    (tailBound : ∀ (n : ℕ) (Q : Finset ℕ) (a : ℕ), Q.card = n → 4 ≤ a →
      (∀ q ∈ Q, a ≤ q) → (∀ q ∈ Q, ∀ q' ∈ Q, q < q' → 2*q+1 ≤ q') →
      ∏ q ∈ Q, (((q:ℚ)+1)/((q:ℚ)-1)) ≤ ((a:ℚ)+1)/((a:ℚ)-3))
    (J : Finset ℕ) (i : ℕ) (hi : 2 ≤ i)
    (hlo : ∀ j ∈ J, i ≤ j)
    (hp : ∀ j ∈ J, (mersenne j).Prime) :
    (∏ j ∈ J, mersenneFactor j) ≤ mersenneWindow i := by
  classical
  let k := i + 16
  let A := J.filter (fun j => j < k)
  let T := J.filter (fun j => ¬ j < k)
  let Q := T.image mersenne
  have hA : A ⊆ windowIndices i := by
    intro j hj
    obtain ⟨hjJ, hjk⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hlo j hjJ, hjk⟩,
      possible_of_prime (hp j hjJ).of_mersenne, possible_of_prime (hp j hjJ)⟩
  have hWindow : ∀ j ∈ windowIndices i, 1 ≤ mersenneFactor j := by
    intro j hj
    exact mersenneFactor_ge_one (hi.trans (Finset.mem_Ico.mp
      (Finset.mem_filter.mp hj).1).1)
  have hSmall : (∏ j ∈ A, mersenneFactor j) ≤
      ∏ j ∈ windowIndices i, mersenneFactor j :=
    Finset.prod_le_prod_of_subset_of_one_le hA
      (fun j hj => (by norm_num : (0:ℚ) ≤ 1).trans (hWindow j (hA hj)))
      (fun j hj _ => hWindow j hj)
  have hk : 4 ≤ mersenne k := by
    calc
      4 ≤ mersenne 3 := by decide
      _ ≤ mersenne k := mersenne_le_mersenne.mpr (by dsimp [k]; omega)
  have hMin : ∀ q ∈ Q, mersenne k ≤ q := by
    intro q hq
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hq
    exact mersenne_le_mersenne.mpr (by
      have := (Finset.mem_filter.mp hj).2
      omega)
  have hDouble : ∀ q ∈ Q, ∀ r ∈ Q, q < r → 2*q+1 ≤ r := by
    intro q hq r hr hqr
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hr
    have hjl : j < l := mersenne_lt_mersenne.mp hqr
    calc
      2 * mersenne j + 1 = mersenne (j+1) := (mersenne_succ j).symm
      _ ≤ mersenne l := mersenne_le_mersenne.mpr (Nat.succ_le_of_lt hjl)
  have hImage : (∏ q ∈ Q, (((q:ℚ)+1)/((q:ℚ)-1))) =
      ∏ j ∈ T, mersenneFactor j := by
    exact Finset.prod_image (fun _ _ _ _ he => strictMono_mersenne.injective he)
  have hTail : (∏ j ∈ T, mersenneFactor j) ≤ farMersenneBound k := by
    rw [← hImage]
    exact tailBound Q.card Q (mersenne k) rfl hk hMin hDouble
  have hTnonneg : 0 ≤ ∏ j ∈ T, mersenneFactor j :=
    Finset.prod_nonneg (fun j hj => (by norm_num : (0:ℚ) ≤ 1).trans
      (mersenneFactor_ge_one (hi.trans (hlo j (Finset.mem_filter.mp hj).1))))
  have hWnonneg : 0 ≤ ∏ j ∈ windowIndices i, mersenneFactor j :=
    Finset.prod_nonneg (fun j hj => (by norm_num : (0:ℚ) ≤ 1).trans (hWindow j hj))
  calc
    (∏ j ∈ J, mersenneFactor j) =
        (∏ j ∈ A, mersenneFactor j) * (∏ j ∈ T, mersenneFactor j) :=
      (Finset.prod_filter_mul_prod_filter_not J (fun j => j < k) mersenneFactor).symm
    _ ≤ (∏ j ∈ windowIndices i, mersenneFactor j) * farMersenneBound k :=
      mul_le_mul hSmall hTail hTnonneg hWnonneg
    _ = mersenneWindow i := rfl

end E1052Gap


namespace E1052Gap

open scoped BigOperators

def mersenneStart (B : ℕ) : ℕ := (B + 1).log2 + 1

def mersenneTail (B : ℕ) : ℚ := mersenneWindow (mersenneStart B)

theorem mersenneStart_ge_two {B : ℕ} (hB : 1 ≤ B) : 2 ≤ mersenneStart B := by
  have h : 1 ≤ (B+1).log2 :=
    (Nat.le_log2 (Nat.succ_ne_zero B)).mpr (by simpa using hB)
  unfold mersenneStart
  omega

theorem mersenneStart_le {B j : ℕ} (h : B < mersenne j) : mersenneStart B ≤ j := by
  have hp : B+1 < 2^j := by
    have := Nat.one_le_pow j 2 (by decide)
    unfold mersenne at h
    omega
  exact (Nat.log2_lt (Nat.succ_ne_zero B)).mpr hp

/-- A cutoff form of the finite-window bound, directly on the prime endpoints. -/
theorem mersenne_tail_bound
    (tailBound : ∀ (n : ℕ) (Q : Finset ℕ) (a : ℕ), Q.card = n → 4 ≤ a →
      (∀ q ∈ Q, a ≤ q) → (∀ q ∈ Q, ∀ q' ∈ Q, q < q' → 2*q+1 ≤ q') →
      ∏ q ∈ Q, (((q:ℚ)+1)/((q:ℚ)-1)) ≤ ((a:ℚ)+1)/((a:ℚ)-3))
    (Q : Finset ℕ) (B : ℕ) (hB : 1 ≤ B)
    (hp : ∀ q ∈ Q, q.Prime) (hlo : ∀ q ∈ Q, B < q)
    (hPow : ∀ q ∈ Q, ∃ j : ℕ, q+1 = 2^j) :
    (∏ q ∈ Q, (((q:ℚ)+1)/((q:ℚ)-1))) ≤ mersenneTail B := by
  classical
  let e := fun q : ℕ => (q+1).log2
  let J := Q.image e
  have he (q) (hq : q ∈ Q) : mersenne (e q) = q := by
    obtain ⟨j, hj⟩ := hPow q hq
    dsimp [e]
    rw [hj, Nat.log2_two_pow]
    simp only [mersenne, ← hj, Nat.add_sub_cancel]
  have hInjective : Set.InjOn e Q := by
    intro q hq r hr hqr
    have hh := congrArg mersenne hqr
    simpa only [he q hq, he r hr] using hh
  have hIndex : ∀ j ∈ J, mersenneStart B ≤ j := by
    intro j hj
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hj
    apply mersenneStart_le
    simpa only [he q hq] using hlo q hq
  have hPrime : ∀ j ∈ J, (mersenne j).Prime := by
    intro j hj
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hj
    simpa only [he q hq] using hp q hq
  calc
    (∏ q ∈ Q, (((q:ℚ)+1)/((q:ℚ)-1))) = ∏ q ∈ Q, mersenneFactor (e q) := by
      apply Finset.prod_congr rfl
      intro q hq
      rw [mersenneFactor, he q hq]
    _ = ∏ j ∈ J, mersenneFactor j := (Finset.prod_image hInjective).symm
    _ ≤ mersenneTail B := mersenne_window_bound tailBound J (mersenneStart B)
      (mersenneStart_ge_two hB) hIndex hPrime

end E1052Gap


namespace E1052GapCert

open E1052ThickPaths E1052OddGap
open scoped BigOperators

theorem blockFactor_eq_prod (free spent : List ℕ) (b j lo : ℕ) :
    blockFactor free spent b j lo =
      ∏ v ∈ blockedLabels free.toFinset ∅ spent.toFinset b j lo, v := by
  let selected := smallLabels.filter fun v =>
    (v==3 && j==b) || (3<v && ((v<lo && !(free.contains v)) || spent.contains v))
  have hN : selected.Nodup := (by decide : smallLabels.Nodup).filter _
  have hSet : selected.toFinset = blockedLabels free.toFinset ∅ spent.toFinset b j lo := by
    ext v
    simp [selected,smallLabels,E1052OddGap.smallLabels,blockedLabels]
  rw [← hSet]
  change selected.prod = selected.toFinset.prod id
  rw [List.prod_toFinset id hN]
  simp

private theorem block_prime {F U : Finset ℕ} {b j lo v : ℕ}
    (hv : v ∈ blockedLabels F ∅ U b j lo) : v.Prime := by
  have h := (Finset.mem_filter.mp hv).1
  simp [E1052OddGap.smallLabels] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem physical_edge {P A : Finset ℕ} {free spent : List ℕ} {b lo r p q : ℕ}
    {may : ℕ → Bool} (hP : Admissible P) (hI : Prefix P A free.toFinset b)
    (hLo : ∀ q ∈ P \ A, lo≤q) (hMay : ∀ q ∈ P, may q=true)
    (hr : r ∈ P \ A) (hp : p ∈ P \ A) (hq : q ∈ P \ A)
    (hSpent : spent.toFinset = shiftMask r) (hNe : q ≠ r) (hd : p ∣ q+1) :
    WeightEdge may (blockFactor free spent b ((r+1).factorization 3) lo) p q := by
  have hpP := hP.primes p (Finset.mem_sdiff.mp hp).1
  have hqP := hP.primes q (Finset.mem_sdiff.mp hq).1
  obtain ⟨m,hm,hme,he⟩ := even_multiplier hpP.1 (by omega) hqP.1 (by omega) hd
  obtain ⟨hpNo,hlabels⟩ := physical_multiplier_mask (banned := ∅)
    hP hI (by simp) hLo hr hp hq hNe he
  refine ⟨m,hm,hme,he,Or.inr ⟨?_,?_,hMay q (Finset.mem_sdiff.mp hq).1⟩⟩
  · exact fun he0 => hpNo (Nat.dvd_of_mod_eq_zero he0)
  · rw [blockFactor_eq_prod,hSpent]
    exact Nat.coprime_prod_right_iff.mpr
      (fun v hv => ((block_prime hv).coprime_iff_not_dvd.mpr (hlabels v hv)).symm)

theorem physical_weight {P A : Finset ℕ} {free spent : List ℕ} {b lo r : ℕ}
    {may : ℕ → Bool} (hP : Admissible P) (hI : Prefix P A free.toFinset b)
    (hLo : ∀ q ∈ P \ A, lo≤q) (hMay : ∀ q ∈ P, may q=true)
    (hr : r ∈ P \ A) (hSpent : spent.toFinset = shiftMask r) (depth : ℕ) (xs : List ℕ)
    (hC : List.IsChain (LeastChild (P \ A)) (r::xs))
    (hMem : ∀ q ∈ r::xs, q ∈ P \ A) :
    pathAbundance r xs ≤ val (pathWeight may (blockFactor free spent b ((r+1).factorization 3) lo)
      depth r) := by
  have hR := (hP.primes r (Finset.mem_sdiff.mp hr).1).2
  apply weight_path depth (by omega)
  have aux (p : ℕ) (ys : List ℕ) (hRp : r≤p)
      (hC : List.IsChain (LeastChild (P \ A)) (p::ys))
      (hMem : ∀ q ∈ p::ys, q ∈ P \ A) :
      List.IsChain (WeightEdge may (blockFactor free spent b ((r+1).factorization 3) lo))
        (p::ys) := by
    induction ys generalizing p with
    | nil => simp
    | cons q ys ih =>
      obtain ⟨he,ht⟩ := List.isChain_cons_cons.mp hC
      have hp := hMem p (by simp)
      have hq := hMem q (by simp)
      have hpP := hP.primes p (Finset.mem_sdiff.mp hp).1
      have hqP := hP.primes q (Finset.mem_sdiff.mp hq).1
      have hpq := shift_factor_lt hqP.1 hqP.2 hpP.1 hpP.2 he.1
      apply List.isChain_cons_cons.mpr
      exact ⟨physical_edge hP hI hLo hMay hr hp hq hSpent (by omega) he.1,
        ih q (by omega) ht (fun v hv => hMem v (List.mem_cons_of_mem _ hv))⟩
  exact aux r xs le_rfl hC hMem

end E1052GapCert


namespace E1052OddGap

open scoped BigOperators
open E1052GapCert

private theorem eraseMask_sublist (free : List ℕ) (m : ℕ) :
    List.Sublist (eraseMask free m) free := by
  induction free generalizing m with
  | nil => simp [eraseMask]
  | cons x xs ih =>
    simp only [eraseMask]
    split
    · exact (ih _).cons_cons _
    · exact (ih _).cons _

/-- Actual endpoints and actual next vertices provide canonical option
fields, including the valuations used in the numerical state update. -/
theorem canonical_option {P A : Finset ℕ} {free : List ℕ} {b E lo hi q : ℕ}
    {may : ℕ → Bool}
    (hP : Admissible P) (hM : StateMatch P A free.toFinset b E lo)
    (hDup : free.Nodup) (hq : q∈P \ A) (hMask : shiftMask q⊆A)
    (hhi : q≤hi) (h23 : q≠23) (h137 : q≠137) (h547 : q≠547)
    (hMay : may q=true) :
    ∃ m, (⟨q,(q+1).factorization 2,(q+1).factorization 3,m⟩ : GapOption) ∈
        options may free b lo hi ∧
      (selectMask free m).toFinset = shiftMask q ∧
      (eraseMask free m).toFinset = free.toFinset \ shiftMask q ∧
      maskPopcount free m = (shiftMask q).card ∧ m<2^free.length := by
  obtain ⟨hqP,hqA⟩ := Finset.mem_sdiff.mp hq
  obtain ⟨hk,he⟩ := shift_factorization hP hqP
  have hb := residual_three_le hP hM.isPrefix (Finset.singleton_subset_iff.mpr hqP)
    (by simpa using hqA : Disjoint {q} A)
  exact options_complete hDup (mask_subset_free hP hM.isPrefix hqP hqA hMask) hk
    (by simpa only [totalVal,Finset.sum_singleton] using hb) he
    (hM.lower q hq) hhi h23 h137 h547 hMay

/-- A genuine least remaining prime is enumerated with an exact free-list
and exact valuation update. -/
theorem next_option_exact {P A : Finset ℕ} {free : List ℕ} {b E lo hi q : ℕ}
    {may : ℕ → Bool}
    (hP : Admissible P) (hM : StateMatch P A free.toFinset b E lo)
    (hDup : free.Nodup) (hq : q∈P \ A) (hLeast : ∀ r∈P \ A,q≤r)
    (hhi : q≤hi) (h23 : q≠23) (h137 : q≠137) (h547 : q≠547)
    (hMay : may q=true) :
    ∃ m, (⟨q,(q+1).factorization 2,(q+1).factorization 3,m⟩ : GapOption) ∈
        options may free b lo hi ∧
      (eraseMask free m ++ [q]).Nodup ∧
      StateMatch P (insert q A) (eraseMask free m ++ [q]).toFinset
        (b-(q+1).factorization 3) (E+(q+1).factorization 2) (q+1) := by
  obtain ⟨hqP,hqA⟩ := Finset.mem_sdiff.mp hq
  have hMask := least_mask_in_prefix hP hqP
    (fun r hr hra => hLeast r (Finset.mem_sdiff.mpr ⟨hr,hra⟩))
  obtain ⟨m,hOpt,_,hErase,_,_⟩ :=
    canonical_option hP hM hDup hq hMask hhi h23 h137 h547 hMay
  have hnodup : (eraseMask free m ++ [q]).Nodup := by
    rw [List.nodup_append']
    refine ⟨(eraseMask_sublist free m).nodup hDup,by simp,?_⟩
    intro v hv hq'
    have he : v=q := by simpa using hq'
    subst v
    have hqF : q∈free.toFinset := List.mem_toFinset.mpr ((eraseMask_sublist free m).subset hv)
    exact hqA ((hM.isPrefix.free q).mp hqF).1
  have hNew : (eraseMask free m ++ [q]).toFinset = insert q (free.toFinset \ shiftMask q) := by
    rw [List.toFinset_append,hErase,Finset.union_comm]
    simp
  exact ⟨m,hOpt,hnodup,hNew.symm ▸ step_match hP hM hq hLeast⟩

end E1052OddGap


namespace E1052OddGap

open scoped BigOperators
open E1052GapCert

theorem scoreDen_list {free : List ℕ} (hDup : free.Nodup) (b : ℕ) :
    scoreDen b free.toFinset = 3^(b+1)*free.prod := by
  unfold scoreDen
  rw [List.prod_toFinset _ hDup]
  simp

/-- Upward-rounded product of the paid tail allowance and the Mersenne
allowance. Both input factors use the verifier's fixed scale. -/
theorem packed_base_sound {B c tail : ℕ} {m : ℚ} (hB : 2 ≤ B)
    (hm : 0 ≤ m) (hM : m ≤ val tail) :
    (pathCap B)^c*m ≤ val (packedBase tail (geo B) c) := by
  have hBq : (2:ℚ)≤B := by exact_mod_cast hB
  have hC : pathCap B = 1+2/((B:ℚ)-1) := by
    unfold pathCap
    field_simp [show (B:ℚ)-1≠0 by linarith] <;> ring
  have hCap : pathCap B≤val (geo B) := by rw [hC]; exact geo_sound hB
  have hC0 : 0≤pathCap B := zero_le_one.trans (pathCap_ge_one hB)
  have hval0 : 0≤val (geo B) := hC0.trans hCap
  have hr := roundUp_sound (n:=geo B^c*tail) (d:=scale^c) (pow_pos (by decide : 0<scale) _)
  push_cast at hr
  calc
    _ ≤ (val (geo B))^c*val tail :=
      mul_le_mul (pow_le_pow_left₀ hC0 hCap _) hM hm (pow_nonneg hval0 _)
    _ = (((geo B:ℚ)^c*(tail:ℚ))/(scale:ℚ)^c)/(scale:ℚ) := by
      unfold val
      rw [div_pow]
      ring
    _ ≤ _ := div_le_div_of_nonneg_right hr scale_pos.le

/-- The gain divides by the exact far-cutoff factor and rounds upward. -/
theorem relative_gain_sound {w B c : ℕ} (hB : 2≤B) :
    val w/(pathCap B)^c ≤ val (relativeGain w B c) := by
  have hBt : 1≤B := by omega
  have hp : (2:ℚ)≤B := by exact_mod_cast hB
  have hR := roundUp_sound (n:=w*(B-1)^c) (d:=(B+1)^c)
    (pow_pos (by omega : 0<B+1) _)
  push_cast [Nat.cast_sub hBt] at hR
  calc
    _ = ((w:ℚ)*((B:ℚ)-1)^c/((B:ℚ)+1)^c)/(scale:ℚ) := by
      rw [val,pathCap,div_pow]
      field_simp [scale_pos.ne',show (B:ℚ)-1≠0 by linarith,
        show (B:ℚ)+1≠0 by linarith] <;> ring
    _ ≤ _ := div_le_div_of_nonneg_right hR scale_pos.le

theorem relative_gain_zero (w B : ℕ) : relativeGain w B 0=w := by
  simp [relativeGain,roundUp]

private theorem comparison_sound {N D u H : ℕ} (hD : 0<D)
    (h : N*(H+1)*u<D*H*scale) :
    (N:ℚ)/D*val u<(H:ℚ)/(H+1) := by
  have hd : 0<(D:ℚ) := by exact_mod_cast hD
  rw [val,div_mul_div_comm]
  apply (div_lt_div_iff₀ (mul_pos hd scale_pos) (by positivity)).mpr
  calc
    _ = (N:ℚ)*((H:ℚ)+1)*u := by ring
    _ < (D:ℚ)*(H:ℚ)*scale := by exact_mod_cast h
    _ = _ := by ring

/-- The natural-number comparison in the certificate proves strict
separation from the forbidden lower endpoint. -/
theorem score_prune_tail {P A F : Finset ℕ} {b E upper : ℕ}
    (hP : Admissible P) (hI : Prefix P A F b) (hE : totalVal A 2=E)
    (hTail : abundance (P \ A)≤val upper)
    (hCmp : scoreNum E*(2^128+1)*upper<scoreDen b F*2^128*scale) :
    abundance P<gapLower := by
  have hT0 : 0<gapTarget := by norm_num [gapTarget]
  have hD := scoreDen_pos hP hI
  have hRat := comparison_sound hD hCmp
  push_cast at hRat
  have ht : abundance P/gapTarget < (2:ℚ)^128/(2^128+1) := by
    calc
      _ = (scoreNum E:ℚ)/scoreDen b F*abundance (P \ A) := by
        rw [abundance_prefix_mul hI.subset,mul_div_right_comm,prefix_score hP hI hE]
      _ ≤ (scoreNum E:ℚ)/scoreDen b F*val upper :=
        mul_le_mul_of_nonneg_left hTail (by positivity)
      _ < _ := hRat
  simpa only [gapLower,mul_comm] using (div_lt_iff₀ hT0).mp ht

end E1052OddGap


namespace E1052OddGap

open scoped BigOperators
open E1052GapCert E1052ThickPaths

theorem list_min_eq_labelOwner (L : List ℕ) : L.min?.getD 0 = labelOwner L.toFinset := by
  by_cases h : L.toFinset.Nonempty
  · have hm : L.min? = some (L.toFinset.min' h) := List.min?_eq_some_iff.mpr
      ⟨List.mem_toFinset.mp (Finset.min'_mem _ h),
        fun r hr => Finset.min'_le L.toFinset r (List.mem_toFinset.mpr hr)⟩
    simp [hm,labelOwner,h]
  · have he : L=[] := by
      simpa using Finset.not_nonempty_iff_eq_empty.mp h
    simp [he,labelOwner]

abbrev GrahamTailBound : Prop :=
  ∀ (n : ℕ) (T : Finset ℕ) (a : ℕ), T.card=n → 4≤a →
      (∀ q∈T,a≤q) → (∀ q∈T,∀ q'∈T,q<q'→2*q+1≤q') →
      (∏ q∈T,(((q:ℚ)+1)/((q:ℚ)-1))) ≤ ((a:ℚ)+1)/((a:ℚ)-3)

/-- The far arm of a local cutoff is bounded by the exact fixed-point
expression computed by the numerical checker. -/
theorem far_product_bound {P A : Finset ℕ} {s : Cursor}
    {may : ℕ→Bool} {lo B cut depth tailNum : ℕ} {opts : List GapOption}
    (hP : Admissible P) (hM : StateMatch P A s.free.toFinset s.b s.E lo)
    (hDup : s.free.Nodup) (hB : 2≤B)
    (h23 : 23∉P) (h137 : 137∉P) (h547 : 547∉P)
    (hMay : ∀ q∈P,may q=true)
    (hFar : ∀ q∈P \ A,cut<q)
    (hOpts : ∀ o∈options may s.free s.b lo B, o∈opts)
    (tailBound : GrahamTailBound)
    (hTailNum : E1052Gap.mersenneTail B≤val tailNum)
    (hPath : ∀ r∈P \ A,∀ spent : List ℕ,spent.toFinset=shiftMask r →
      ∀ xs : List ℕ,List.IsChain (LeastChild (P \ A)) (r::xs) →
      (∀ q∈r::xs,q∈P \ A) →
      pathAbundance r xs≤val
        (pathWeight may (blockFactor s.free spent s.b ((r+1).factorization 3) lo) depth r)) :
    abundance (P \ A) ≤ val (scaledMul
      (packedBase tailNum (geo B) (s.free.length+s.b))
      (packingCap s.free s.b
        ((opts.filter (fun o => cut<o.p)).map (weightOption may s.free s.b lo B depth)))) := by
  classical
  let choice := opts.filter (fun o => cut<o.p)
  let item := weightOption may s.free s.b lo B depth
  let items := choice.map item
  have hChoice (r : ℕ) (hr : residualTerminal P A r) (hrB : r≤B) :
      ∃ o∈choice,o.p=r ∧ o.threes=(r+1).factorization 3 ∧
        (selectMask s.free o.mask).toFinset=shiftMask r ∧
        (selectMask s.free o.mask).length=(shiftMask r).card := by
    obtain ⟨hrP,hrA⟩ := Finset.mem_sdiff.mp hr.1
    have hMask := terminal_mask_in_prefix hP hrP hr.2
    obtain ⟨m,hm,hset,_,hlen,_⟩ := canonical_option hP hM hDup hr.1 hMask hrB
      (fun h => h23 (h ▸ hrP)) (fun h => h137 (h ▸ hrP)) (fun h => h547 (h ▸ hrP))
      (hMay r hrP)
    refine ⟨⟨r,(r+1).factorization 2,(r+1).factorization 3,m⟩,?_,rfl,rfl,hset,hlen⟩
    exact List.mem_filter.mpr ⟨hOpts _ hm,by simpa using hFar r hr.1⟩
  let picked (r : ℕ) : GapOption :=
    if h : residualTerminal P A r ∧ r≤B then Classical.choose (hChoice r h.1 h.2)
    else ⟨r,0,0,0⟩
  have hp (r : ℕ) (hr : residualTerminal P A r) (hrB : r≤B) :
      picked r∈choice ∧ (picked r).p=r ∧ (picked r).threes=(r+1).factorization 3 ∧
        (selectMask s.free (picked r).mask).toFinset=shiftMask r ∧
        (selectMask s.free (picked r).mask).length=(shiftMask r).card := by
    simpa only [picked,dif_pos (show residualTerminal P A r ∧ r≤B from ⟨hr,hrB⟩)]
      using Classical.choose_spec (hChoice r hr hrB)
  let raw r := pathWeight may
    (blockFactor s.free (selectMask s.free (picked r).mask) s.b (picked r).threes lo)
    depth (picked r).p
  let w : ℕ→ℚ := fun r => val (raw r)
  have hW0 (r : ℕ) : 0≤w r := div_nonneg (by positivity) scale_pos.le
  have hGain (r : ℕ) (hr : residualTerminal P A r) (hrB : r≤B) :
      (item (picked r)).gain=relativeGain (raw r) B (endpointCost r) := by
    obtain ⟨_,_,ht,_,hlen⟩ := hp r hr hrB
    simp only [item,weightOption,raw,hlen,ht,endpointCost]
  have hOwner (r : ℕ) (hr : residualTerminal P A r) (hrB : r≤B) :
      (item (picked r)).owner=labelOwner (shiftMask r) := by
    obtain ⟨_,_,_,hm,_⟩ := hp r hr hrB
    change (selectMask s.free (picked r).mask).min?.getD 0 = _
    rw [list_min_eq_labelOwner,hm]
  have hItem (r : ℕ) (hr : residualTerminal P A r) (hrB : r≤B) :
      item (picked r)∈items :=
    List.mem_map.mpr ⟨picked r,(hp r hr hrB).1,rfl⟩
  have hNear (r : ℕ) (hr : residualTerminal P A r) (hrB : r≤B) (xs : List ℕ)
      (hC : List.IsChain (LeastChild (P \ A)) (r::xs))
      (hMem : ∀ q∈r::xs,q∈P \ A) : pathAbundance r xs≤w r := by
    obtain ⟨_,hq,hj,hm,_⟩ := hp r hr hrB
    simpa only [w,raw,hq,hj] using hPath r hr.1 _ hm xs hC hMem
  have hFree (T : Finset ℕ)
      (hT : ∀ r∈T,residualTerminal P A r ∧ r≤B ∧ endpointCost r=0) :
      (∏ r∈T,w r)≤val (freeFactors items) := by
    apply free_portion_sound (fun r _ => hW0 r)
    intro r hr
    obtain ⟨hrT,hrB,hr0⟩ := hT r hr
    have hc : (shiftMask r).card=0 := by unfold endpointCost at hr0; omega
    have hj : (r+1).factorization 3=0 := by unfold endpointCost at hr0; omega
    have hFreeOwner : (item (picked r)).owner=0 := by
      rw [hOwner r hrT hrB,Finset.card_eq_zero.mp hc]
      simp [labelOwner]
    have hFreeThree : (item (picked r)).threes=0 := by
      change (picked r).threes=0
      rw [(hp r hrT hrB).2.2.1,hj]
    refine ⟨item (picked r),hItem r hrT hrB,(hp r hrT hrB).2.1,?_,?_⟩
    · simp [freeSelector,hFreeOwner,hFreeThree]
    · rw [hGain r hrT hrB,hr0,relative_gain_zero]
  let paidBound := val (scaledMul (multiplyCaps (labelCap items) s.free)
    (threeCap (byThree items) s.b s.b))
  have hPaid (T : Finset ℕ)
      (hT : ∀ r∈T,residualTerminal P A r ∧ r≤B ∧ 0<endpointCost r ∧
         1<w r/(pathCap B)^(endpointCost r))
      (hDisj : (T:Set ℕ).PairwiseDisjoint shiftMask)
      (hMask : ∀ r∈T,shiftMask r⊆s.free.toFinset)
      (hb : totalVal T 3 ≤ s.b) :
      (∏ r∈T,w r/(pathCap B)^(endpointCost r))≤paidBound := by
    apply paid_portion_sound (j:=fun r=>(r+1).factorization 3) hDup hDisj hMask hb
    · intro r _
      exact div_nonneg (hW0 r) (pow_nonneg (zero_le_one.trans (pathCap_ge_one hB)) _)
    · intro r hr hMask0
      have hc := (hT r hr).2.2.1
      exact Nat.succ_le_of_lt (by simpa only [endpointCost,hMask0,Finset.card_empty,zero_add] using hc)
    · intro r hr
      obtain ⟨hrT,hrB,_,_⟩ := hT r hr
      refine ⟨item (picked r),hItem r hrT hrB,hOwner r hrT hrB,(hp r hrT hrB).2.2.1,?_⟩
      rw [hGain r hrT hrB]
      exact relative_gain_sound hB
  have hLong (T : Finset ℕ)
      (hT : ∀ r∈T,residualTerminal P A r ∧ B<r ∧ endpointCost r=0) :
      (∏ r∈T,pathCap r)≤E1052Gap.mersenneTail B := by
    apply E1052Gap.mersenne_tail_bound tailBound T B (by omega)
    · intro r hr
      exact (hP.primes r (Finset.mem_sdiff.mp (hT r hr).1.1).1).1
    · intro r hr
      exact (hT r hr).2.1
    · intro r hr
      obtain ⟨k,_,he⟩ := zero_cost_shift hP (Finset.mem_sdiff.mp (hT r hr).1.1).1 (hT r hr).2.2
      exact ⟨k,he⟩
  have hTail1 : 1≤E1052Gap.mersenneTail B := by
    simpa using hLong ∅ (by simp)
  have ht0 : 0≤E1052Gap.mersenneTail B := zero_le_one.trans hTail1
  have hAb := packing_abundance_le hP hM.isPrefix hB hW0 hNear hFree hPaid hLong
  rw [List.toFinset_card_of_nodup hDup] at hAb
  have hBase := packed_base_sound (c:=s.free.length+s.b) hB ht0 hTailNum
  have hP0 : 0≤val (freeFactors items)*paidBound :=
    mul_nonneg (div_nonneg (by positivity) scale_pos.le) (div_nonneg (by positivity) scale_pos.le)
  have hBd0 : 0≤val (packedBase tailNum (geo B) (s.free.length+s.b)) :=
    div_nonneg (by positivity) scale_pos.le
  calc
    _ ≤ (pathCap B)^(s.free.length+s.b) * val (freeFactors items) * paidBound *
      E1052Gap.mersenneTail B := hAb
    _ = ((pathCap B)^(s.free.length+s.b)*E1052Gap.mersenneTail B) *
      (val (freeFactors items)*paidBound) := by ring
    _ ≤ val (packedBase tailNum (geo B) (s.free.length+s.b))*
      val (packingCap s.free s.b items) :=
      mul_le_mul hBase (scaledMul_sound _ _) hP0 hBd0
    _ ≤ _ := scaledMul_sound _ _

end E1052OddGap


namespace E1052OddGap

open scoped BigOperators
open E1052GapCert

def CursorMatch (P : Finset ℕ) (s : Cursor) : Prop :=
  ∃ A : Finset ℕ, s.free.Nodup ∧ StateMatch P A s.free.toFinset s.b s.E s.floor

theorem initial_cursor_match {P : Finset ℕ} (hP : Admissible P) :
    CursorMatch P ⟨[],4,0,5⟩ :=
  ⟨∅,by simp,initial_match hP⟩

private theorem namedCut_le {lo B cutIndex : ℕ} {opts : List GapOption}
    (hlo : lo≤B) : namedCut lo B cutIndex opts≤B := by
  unfold namedCut
  split
  · omega
  · exact min_le_left _ _

/-- A successful verifier node either proves the desired strict gap or
leaves a child matching the same admissible completion. -/
theorem gapJudge_sound {P : Finset ℕ} {may : ℕ→Bool} {tail : ℕ→ℕ}
    (hP : Admissible P) (h23 : 23∉P) (h137 : 137∉P) (h547 : 547∉P)
    (hMay : ∀ q∈P,may q=true)
    (tailBound : GrahamTailBound)
    (hTail : ∀ i : ℕ, (2 ≤ i) → (i ≤ 128) → E1052Gap.mersenneWindow i ≤ val (tail i))
    (hBelow : abundance P<gapTarget)
    {s : Cursor} {stepsOut : List Cursor} {shift cutIndex depth : ℕ}
    (hJudge : gapJudge may tail s shift cutIndex depth=some stepsOut)
    (hMatch : CursorMatch P s) :
    abundance P<gapLower ∨ ∃ t∈stepsOut,CursorMatch P t := by
  obtain ⟨A,hDup,hM⟩ := hMatch
  have hNum : scoreNum s.E=cursorN s := rfl
  have hDen : scoreDen s.b s.free.toFinset=cursorD s := scoreDen_list hDup _
  have hAp : abundance A<gapTarget := (abundance_mono hM.isPrefix.subset).trans_lt hBelow
  have hLive : cursorN s<cursorD s := by
    rw [←hNum,←hDen]
    exact (prefix_below_target hP hM.isPrefix hM.twos).mp hAp
  have hDead : ¬ cursorD s≤cursorN s := Nat.not_le_of_lt hLive
  let lo := nextFloor s
  let B := lo*2^shift
  let i := E1052Gap.mersenneStart B
  let opts := sortOptions (options may s.free s.b lo B)
  let cut := namedCut lo B cutIndex opts
  let far := (opts.filter (fun o => cut<o.p)).map (weightOption may s.free s.b lo B depth)
  let base := packedBase (tail i) (geo B) (s.free.length+s.b)
  let bound := scaledMul base (packingCap s.free s.b far)
  let children := (opts.filter (fun o => o.p≤cut)).map (childCursor s)
  change (if cursorD s≤cursorN s then some [] else
    if fixedBits*(cursorD s-cursorN s)≤cursorN s then none else
      if (B < 2) ∨ (128 < i) then none else
        if cursorN s*(fixedBits+1)*bound<cursorD s*fixedBits*scale then some children else none)
      = some stepsOut at hJudge
  rw [if_neg hDead] at hJudge
  split at hJudge
  · contradiction
  next hGap =>
    split at hJudge
    · contradiction
    next hWindow =>
      split at hJudge
      · rename_i hCmp
        have he : children=stepsOut := Option.some.inj hJudge
        have hB : 2≤B := Nat.not_lt.mp (fun hn => hWindow (Or.inl hn))
        have hi : i≤128 := Nat.not_lt.mp (fun hn => hWindow (Or.inr hn))
        have hloB : lo≤B := by
          change lo≤lo*2^shift
          simpa using Nat.mul_le_mul_left lo (Nat.one_le_pow shift 2 (by decide))
        have hcutB : cut≤B := namedCut_le hloB
        have hLo : ∀ q∈P \ A,lo≤q := by
          intro q hq
          change max s.floor (cursorN s/(cursorD s-cursorN s)+1)≤q
          rw [←hNum,←hDen]
          exact max_le (hM.lower q hq) (integer_remaining_prime_lower hP hM.isPrefix
            hM.twos hq hBelow)
        have hM' : StateMatch P A s.free.toFinset s.b s.E lo :=
          ⟨hM.isPrefix,hM.twos,hLo⟩
        have hOpts : ∀ o∈options may s.free s.b lo B,o∈opts :=
          fun _ hm => mem_sortOptions.mpr hm
        have hSelf : abundance A<gapLower := by
          apply score_prefix_safe hP hM hBelow
          intro _
          rw [hNum,hDen]
          exact Nat.lt_of_not_ge hGap
        have farResult (_ : (P \ A).Nonempty) (hf : ∀ q∈P \ A,cut<q) :
            abundance P<gapLower := by
          have hTailB : E1052Gap.mersenneTail B≤val (tail i) :=
            hTail i (E1052Gap.mersenneStart_ge_two (by omega)) hi
          have hBound : abundance (P \ A)≤val bound :=
            far_product_bound hP hM' hDup hB h23 h137 h547 hMay hf hOpts tailBound hTailB
              (fun r hr spent hs xs hc hm =>
                physical_weight hP hM.isPrefix hLo hMay hr hs depth xs hc hm)
          exact score_prune_tail hP hM.isPrefix hM.twos hBound
            (by simpa only [hNum,hDen,fixedBits] using hCmp)
        have childResult (q : ℕ) (hq : q∈P \ A)
            (hLeast : ∀ r∈P \ A,q≤r) (hCut : q≤cut) :
            ∃ t∈children,t.free.Nodup ∧ StateMatch P (insert q A) t.free.toFinset t.b t.E t.floor := by
          have hqP := (Finset.mem_sdiff.mp hq).1
          obtain ⟨m,hm,hNd,hNext⟩ :=
            next_option_exact hP hM' hDup hq hLeast (hCut.trans hcutB)
              (fun he => h23 (he ▸ hqP)) (fun he => h137 (he ▸ hqP))
              (fun he => h547 (he ▸ hqP)) (hMay q hqP)
          let o : GapOption := ⟨q,(q+1).factorization 2,(q+1).factorization 3,m⟩
          refine ⟨childCursor s o,?_,hNd,hNext⟩
          exact List.mem_map.mpr ⟨o,List.mem_filter.mpr
            ⟨hOpts o hm,decide_eq_true (show o.p≤cut from hCut)⟩,rfl⟩
        rcases cut_completes_or_steps (children:=children)
            (matching:=fun A (t : Cursor) =>
              t.free.Nodup ∧ StateMatch P A t.free.toFinset t.b t.E t.floor)
            hM.isPrefix.subset hSelf farResult childResult with
          hd | ⟨q,_,t,ht,hNd,hNext⟩
        · exact Or.inl hd
        · exact Or.inr ⟨t,he ▸ ht,insert q A,hNd,hNext⟩
      · contradiction

end E1052OddGap
namespace E1052GapCert

/-- A successful block preserves a matching point on its worklist unless
one of its checked local deductions has already proved the goal. -/
theorem runBlock_progress {may : ℕ → Bool} {tail : ℕ → ℕ}
    {matching : Cursor → Prop} {Goal : Prop}
    (step : ∀ {s : Cursor} {todo : List Cursor} {shift cut depth : ℕ},
      gapJudge may tail s shift cut depth = some todo → matching s →
      Goal ∨ ∃ t ∈ todo, matching t)
    {steps hints : ℕ} {stack result : List Cursor}
    (hRun : runBlock may tail steps stack hints = some result)
    (hStack : ∃ s ∈ stack, matching s) :
    Goal ∨ ∃ s ∈ result, matching s := by
  induction steps generalizing stack hints with
  | zero =>
    have he : stack = result := by simpa [runBlock] using hRun
    exact Or.inr (he ▸ hStack)
  | succ steps ih =>
    cases stack with
    | nil => simp [runBlock] at hRun
    | cons s rest =>
      cases hJudge : gapJudge may tail s ((hints%256)/4) ((hints/256)%256) ((hints%256)%4) with
      | none =>
        have hNone : (none : Option (List Cursor)) = some result := by
          simpa only [runBlock,hJudge] using hRun
        cases hNone
      | some todo =>
        have hNext : runBlock may tail steps (todo++rest) (hints/65536) = some result := by
          simpa only [runBlock,hJudge] using hRun
        obtain ⟨r,hr,hMatch⟩ := hStack
        rcases List.mem_cons.mp hr with rfl | hr
        · rcases step hJudge hMatch with hGoal | ⟨t,ht,hT⟩
          · exact Or.inl hGoal
          · exact ih hNext ⟨t,List.mem_append.mpr (Or.inl ht),hT⟩
        · exact ih hNext ⟨r,List.mem_append.mpr (Or.inr hr),hMatch⟩

theorem runBlock_closed {may : ℕ → Bool} {tail : ℕ → ℕ}
    {matching : Cursor → Prop} {Goal : Prop}
    (step : ∀ {s : Cursor} {todo : List Cursor} {shift cut depth : ℕ},
      gapJudge may tail s shift cut depth = some todo → matching s →
      Goal ∨ ∃ t ∈ todo, matching t)
    {steps hints : ℕ} {stack : List Cursor}
    (hRun : runBlock may tail steps stack hints = some [])
    (hStack : ∃ s ∈ stack, matching s) : Goal := by
  simpa using runBlock_progress step hRun hStack

end E1052GapCert

namespace E1052OddGap

open scoped BigOperators

/-- Convert the rational search conclusion to the registered natural-number
inequality. The hypothesis isolates the verified search certificate. -/
theorem registered_shape
    (certificate : ∀ P : Finset ℕ, Admissible P → 23 ∉ P → 137 ∉ P → 547 ∉ P →
      abundance P < gapTarget → abundance P < gapLower) :
    ∀ P : Finset ℕ,
      ((∀ p ∈ P, p.Prime ∧ 3 < p) ∧
      (∑ p ∈ P, (p+1).factorization 3) ≤ 4 ∧
      ∀ r, 3 < r → (∑ p ∈ P, (p+1).factorization r) ≤ if r ∈ P then 1 else 0) →
      23 ∉ P → 137 ∉ P → 547 ∉ P →
      let S := 128 * ∏ p ∈ P, (p+1)
      let K := 243 * ∏ p ∈ P, p
      S < K → (2^128+1)*S < 2^128*K := by
  intro P hP h23 h137 h547
  let S := 128 * ∏ p ∈ P, (p+1)
  let K := 243 * ∏ p ∈ P, p
  change S < K → (2^128+1)*S < 2^128*K
  intro hSK
  have hA : Admissible P := ⟨hP.1,hP.2.1,hP.2.2⟩
  have hProd : 0 < ∏ q ∈ P, (q:ℚ) :=
    Finset.prod_pos (fun q hq => by exact_mod_cast (hA.primes q hq).1.pos)
  have hK : (0:ℚ) < K := by
    unfold K
    push_cast
    exact mul_pos (by norm_num) hProd
  have hT : 0 < gapTarget := by norm_num [gapTarget]
  have hRatio : abundance P / gapTarget = (S:ℚ)/K := by
    rw [abundance_as_quotient hA Finset.Subset.rfl]
    unfold gapTarget S K
    push_cast
    field_simp [ne_of_gt hProd]
  have hBelow : abundance P < gapTarget := by
    rw [← div_lt_one hT,hRatio,div_lt_one hK]
    exact_mod_cast hSK
  have hG := certificate P hA h23 h137 h547 hBelow
  have hGap : (S:ℚ)/K < (2:ℚ)^128/(2^128+1) := by
    rw [← hRatio,div_lt_iff₀ hT]
    simpa [gapLower,mul_comm] using hG
  have hCross := (div_lt_div_iff₀ hK (by positivity)).mp hGap
  have hNat : S*(2^128+1) < 2^128*K := by
    exact_mod_cast hCross
  simpa only [mul_comm S (2^128+1)] using hNat

end E1052OddGap

namespace E1052GapCert

/-- A chain of separately verified evaluations permits bounded chunks of
the search to be checked without reducing the entire traversal at once. -/
inductive CertifiedBlocks (may : ℕ → Bool) (tail : ℕ → ℕ) :
    List Cursor → List Cursor → Prop where
  | refl (stack : List Cursor) : CertifiedBlocks may tail stack stack
  | cons {initial next final : List Cursor} {steps hints : ℕ} :
      runBlock may tail steps initial hints = some next →
      CertifiedBlocks may tail next final → CertifiedBlocks may tail initial final

theorem CertifiedBlocks.progress {may : ℕ → Bool} {tail : ℕ → ℕ}
    {matching : Cursor → Prop} {Goal : Prop}
    (step : ∀ {s : Cursor} {todo : List Cursor} {shift cut depth : ℕ},
      gapJudge may tail s shift cut depth = some todo → matching s →
      Goal ∨ ∃ t ∈ todo, matching t)
    {initial final : List Cursor}
    (blocks : CertifiedBlocks may tail initial final)
    (hInitial : ∃ s ∈ initial, matching s) :
    Goal ∨ ∃ s ∈ final, matching s := by
  induction blocks with
  | refl _ => exact Or.inr hInitial
  | cons hRun _ ih =>
    rcases runBlock_progress step hRun hInitial with hGoal | hNext
    · exact Or.inl hGoal
    · exact ih hNext

end E1052GapCert

namespace E1052OddGap

open E1052GapCert

theorem admissible_gap_from_blocks {may : ℕ → Bool} {tail : ℕ → ℕ}
    (primeMay : ∀ q : ℕ, q.Prime → may q = true)
    (tailBound : GrahamTailBound)
    (hTail : ∀ i : ℕ, 2 ≤ i → i ≤ 128 → E1052Gap.mersenneWindow i ≤ val (tail i))
    (blocks : CertifiedBlocks may tail [⟨[],4,0,5⟩] []) :
    ∀ P : Finset ℕ, Admissible P → 23 ∉ P → 137 ∉ P → 547 ∉ P →
      abundance P < gapTarget → abundance P < gapLower := by
  intro P hP h23 h137 h547 hBelow
  have hMay : ∀ q ∈ P, may q = true :=
    fun q hq => primeMay q (hP.primes q hq).1
  have hInitial : ∃ s ∈ ([⟨[],4,0,5⟩] : List Cursor), CursorMatch P s :=
    ⟨⟨[],4,0,5⟩,by simp,initial_cursor_match hP⟩
  simpa using CertifiedBlocks.progress
    (gapJudge_sound hP h23 h137 h547 hMay tailBound hTail hBelow) blocks hInitial

theorem admissible_gap_from_run {may : ℕ → Bool} {tail : ℕ → ℕ}
    (primeMay : ∀ q : ℕ, q.Prime → may q = true)
    (tailBound : GrahamTailBound)
    (hTail : ∀ i : ℕ, 2 ≤ i → i ≤ 128 → E1052Gap.mersenneWindow i ≤ val (tail i))
    {steps hints : ℕ} (hRun : runBlock may tail steps [⟨[],4,0,5⟩] hints = some []) :
    ∀ P : Finset ℕ, Admissible P → 23 ∉ P → 137 ∉ P → 547 ∉ P →
      abundance P < gapTarget → abundance P < gapLower :=
  admissible_gap_from_blocks primeMay tailBound hTail (.cons hRun (.refl []))

end E1052OddGap


namespace E1052OddGap

open E1052GapCert

theorem registered_if_blocks {may : ℕ → Bool} {tail : ℕ → ℕ}
    (primeMay : ∀ q : ℕ, q.Prime → may q = true)
    (hTail : ∀ i : ℕ, 2 ≤ i → i ≤ 128 → E1052Gap.mersenneWindow i ≤ val (tail i))
    (blocks : CertifiedBlocks may tail [⟨[],4,0,5⟩] []) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1.H2 :=
  registered_shape (admissible_gap_from_blocks primeMay
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1.tail_bound hTail blocks)

end E1052OddGap

#print axioms E1052OddGap.registered_if_blocks
