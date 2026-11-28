-- Uses the role-separation lemma from @CataP97, team note #194707.
-- Independently checked with Lean 4.33.1 and the pinned Mathlib version.
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import FormalConjecturesForMathlib.Geometry.«2d»
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring


/-!
Finite geometric extraction for the tripartite step of Erdős 101.
This file proves only the finite extraction, not the unresolved lifting target.
The finite-line and determined-line helpers adapt @ubuwaits's proved helpers
in reductions/Erdos101.erdos_101.R1.lean.
-/

namespace OMA.GeometryExtraction

open EuclideanGeometry
open scoped Classical

lemma four_lines_finite (S : Finset ℝ²) :
    (linesWithPointsFor 4 (S : Set ℝ²)).Finite := by
  apply (S.finite_toSet.image2 (fun p q => line[ℝ, p, q]) S.finite_toSet).subset
  rintro L ⟨⟨p, hp, q, hq, _, he⟩, _⟩
  exact ⟨p, hp, q, hq, he⟩

lemma line_through {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p q : ℝ²}
    (hp : p ∈ L) (hq : q ∈ L) (hne : p ≠ q) : line[ℝ, p, q] = L := by
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hne

/-- Choose one ordered triple of distinct points on each exact four-point line.
The triple family has exactly as many members as there are four-point lines,
and the line determined by the first two coordinates is injective on it. -/
theorem extract_four_point_lines (S : Finset ℝ²) :
    ∃ T : Finset (S × S × S),
      T.card = (linesWithPointsFor 4 (S : Set ℝ²)).ncard ∧
      (T : Set (S × S × S)).InjOn
        (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) ∧
      ∀ e ∈ T, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
        line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        (e.2.2 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] := by
  classical
  let : Fintype (linesWithPointsFor 4 (S : Set ℝ²)) := (four_lines_finite S).fintype
  have hex : ∀ L : linesWithPointsFor 4 (S : Set ℝ²),
      ∃ e : S × S × S,
        e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
        line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] = (L : AffineSubspace ℝ ℝ²) ∧
        (e.2.2 : ℝ²) ∈ (L : AffineSubspace ℝ ℝ²) := by
    intro L
    have hfinite : ((L : Set ℝ²) ∩ (S : Set ℝ²)).Finite :=
      S.finite_toSet.subset Set.inter_subset_right
    have hcard : 2 < ((L : Set ℝ²) ∩ (S : Set ℝ²)).ncard := by
      rw [L.property.2]
      decide
    obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ :=
      (Set.two_lt_ncard_iff hfinite).mp hcard
    refine ⟨(⟨a, ha.2⟩, ⟨b, hb.2⟩, ⟨c, hc.2⟩), ?_, ?_, ?_, ?_, hc.1⟩
    · exact fun h => hab (congrArg Subtype.val h)
    · exact fun h => hac (congrArg Subtype.val h)
    · exact fun h => hbc (congrArg Subtype.val h)
    · exact line_through L.property ha.1 hb.1 hab
  choose f hdist₁ hdist₂ hdist₃ hline hthird using hex
  have hinj : Function.Injective f := by
    intro L M h
    apply Subtype.ext
    calc
      (L : AffineSubspace ℝ ℝ²) =
          line[ℝ, ((f L).1 : ℝ²), ((f L).2.1 : ℝ²)] := (hline L).symm
      _ = line[ℝ, ((f M).1 : ℝ²), ((f M).2.1 : ℝ²)] :=
        congrArg (fun e : S × S × S => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) h
      _ = (M : AffineSubspace ℝ ℝ²) := hline M
  let T : Finset (S × S × S) := Finset.univ.image f
  refine ⟨T, ?_, ?_, ?_⟩
  · dsimp only [T]
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
    exact Set.fintypeCard_eq_ncard _
  · intro e he e' he' heq
    obtain ⟨L, _, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨M, _, rfl⟩ := Finset.mem_image.mp he'
    have hLM : L = M :=
      Subtype.ext ((hline L).symm.trans (heq.trans (hline M)))
    exact congrArg f hLM
  · intro e he
    obtain ⟨L, _, rfl⟩ := Finset.mem_image.mp he
    refine ⟨hdist₁ L, hdist₂ L, hdist₃ L, ?_, ?_⟩
    · rw [hline L]
      exact L.property
    · rw [hline L]
      exact hthird L

end OMA.GeometryExtraction

-- Scratch audits: omit these commands from a submission file.


-- Adapted from @CataP97, team note #194707, commit 33c6be42752c29bc3bf6ac4e38add67e1c551626.
namespace LTSRoles

theorem exists_separated_roles {P : Type*} [Finite P]
    (T : Finset (P × P × P)) (hdistinct : ∀ e ∈ T, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2) :
    ∃ color : P → Fin 3,
      T.card ≤ 27 * (T.filter (fun e => color e.1 = 0 ∧ color e.2.1 = 1 ∧ color e.2.2 = 2)).card := by
  classical
  let := Fintype.ofFinite P
  let colorings : Finset (P → Fin 3) := Finset.univ
  let good (c : P → Fin 3) (e : P × P × P) := c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2
  let valid := (colorings ×ˢ T).filter (fun a => good a.1 a.2)
  let assign (c : P → Fin 3) (e : P × P × P) :=
    Function.update (Function.update (Function.update c e.1 0) e.2.1 1) e.2.2 2
  let encode (a : (P → Fin 3) × (P × P × P)) :=
    ((assign a.1 a.2, a.2), (a.1 a.2.1, a.1 a.2.2.1, a.1 a.2.2.2))
  let metadata : Finset (Fin 3 × Fin 3 × Fin 3) := Finset.univ
  have hmaps : Set.MapsTo encode (colorings ×ˢ T : Finset _) (valid ×ˢ metadata : Finset _) := by
    rintro ⟨c, e⟩ ha
    have he := (Finset.mem_product.mp ha).2
    obtain ⟨hxy, hxz, hyz⟩ := hdistinct e he
    have hg : good (assign c e) e := by
      simp [good, assign, hxy, hxz, hyz]
    exact Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, he⟩, hg⟩, Finset.mem_univ _⟩
  have hinj : Set.InjOn encode (colorings ×ˢ T : Finset _) := by
    rintro ⟨c, e⟩ _ ⟨d, f⟩ _ h
    have hef : e = f := congrArg (fun a => a.1.2) h
    subst f
    have ha : assign c e = assign d e := congrArg (fun a => a.1.1) h
    have hx : c e.1 = d e.1 := congrArg (fun a => a.2.1) h
    have hy : c e.2.1 = d e.2.1 := congrArg (fun a => a.2.2.1) h
    have hz : c e.2.2 = d e.2.2 := congrArg (fun a => a.2.2.2) h
    refine Prod.ext (funext fun p => ?_) rfl
    by_cases hpx : p = e.1
    · simpa [hpx] using hx
    by_cases hpy : p = e.2.1
    · simpa [hpy] using hy
    by_cases hpz : p = e.2.2
    · simpa [hpz] using hz
    simpa [assign, hpx, hpy, hpz] using congrFun ha p
  have hinjection := Finset.card_le_card_of_injOn encode hmaps hinj
  have hm : metadata.card = 27 := by simp [metadata, Fintype.card_prod]
  rw [Finset.card_product, Finset.card_product, hm] at hinjection
  have hc : colorings.Nonempty := ⟨fun _ => 0, Finset.mem_univ _⟩
  obtain ⟨c, -, hmax⟩ := colorings.exists_max_image (fun c => (T.filter (good c)).card) hc
  have hvalid : valid.card ≤ colorings.card * (T.filter (good c)).card := by
    calc
      valid.card = ∑ a ∈ colorings ×ˢ T, if good a.1 a.2 then 1 else 0 :=
        (Finset.sum_boole (R := ℕ) (fun a => good a.1 a.2) (colorings ×ˢ T)).symm
      _ = ∑ c' ∈ colorings, (T.filter (good c')).card := by
        rw [Finset.sum_product]
        apply Finset.sum_congr rfl
        intro c' _
        exact Finset.sum_boole (R := ℕ) (good c') T
      _ ≤ ∑ _ ∈ colorings, (T.filter (good c)).card := Finset.sum_le_sum hmax
      _ = _ := by simp
  refine ⟨c, ?_⟩
  have hmul : colorings.card * T.card ≤ colorings.card * (27 * (T.filter (good c)).card) := by
    calc
      _ ≤ valid.card * 27 := hinjection
      _ ≤ (colorings.card * (T.filter (good c)).card) * 27 := Nat.mul_le_mul_right 27 hvalid
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_left hmul (Finset.card_pos.mpr hc)


theorem separate_finset_triples {P : Type*} (S : Finset P)
    (T : Finset (S × S × S))
    (hdistinct : ∀ e ∈ T, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2) :
    ∃ S1 S2 S3 : Finset P,
      S1 ⊆ S ∧ S2 ⊆ S ∧ S3 ⊆ S ∧
      Disjoint S1 S2 ∧ Disjoint S1 S3 ∧ Disjoint S2 S3 ∧
      ∃ U : Finset (S × S × S), U ⊆ T ∧ T.card ≤ 27 * U.card ∧
        ∀ e ∈ U, (e.1 : P) ∈ S1 ∧ (e.2.1 : P) ∈ S2 ∧ (e.2.2 : P) ∈ S3 := by
  classical
  obtain ⟨color, hc⟩ := exists_separated_roles T hdistinct
  let cls (k : Fin 3) : Finset P :=
    (Finset.univ.filter (fun p : S => color p = k)).image Subtype.val
  have mem_cls (k : Fin 3) (p : S) : (p : P) ∈ cls k ↔ color p = k := by
    constructor
    · intro hp
      obtain ⟨q, hq, hqp⟩ := Finset.mem_image.mp hp
      have hqp' : q = p := Subtype.ext hqp
      subst q
      exact (Finset.mem_filter.mp hq).2
    · intro hp
      exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩, rfl⟩
  have sub (k : Fin 3) : cls k ⊆ S := by
    intro p hp
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hp
    exact q.property
  have disj {i j : Fin 3} (hij : i ≠ j) : Disjoint (cls i) (cls j) := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    let q : S := ⟨p, sub i hp⟩
    have hi : color q = i := (mem_cls i q).mp hp
    have hj : color q = j := (mem_cls j q).mp hq
    exact hij (hi.symm.trans hj)
  refine ⟨cls 0, cls 1, cls 2, sub 0, sub 1, sub 2,
    disj (by decide), disj (by decide), disj (by decide),
    T.filter (fun e => color e.1 = 0 ∧ color e.2.1 = 1 ∧ color e.2.2 = 2),
    Finset.filter_subset _ _, hc, ?_⟩
  intro e he
  obtain ⟨hx, hy, hz⟩ := (Finset.mem_filter.mp he).2
  exact ⟨(mem_cls 0 e.1).mpr hx, (mem_cls 1 e.2.1).mpr hy, (mem_cls 2 e.2.2).mpr hz⟩

end LTSRoles



namespace OMA.TripartiteExtraction

open EuclideanGeometry
open scoped Classical

theorem tripartite_extraction :
    ∀ δ : ℝ, 0 < δ → ∃ ρ : ℝ, 0 < ρ ∧ ∃ N : ℕ, ∀ S : Finset ℝ²,
      N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
      δ * (S.card : ℝ) ^ 2 ≤ (linesWithPointsFor 4 (S : Set ℝ²)).ncard →
      ∃ S1 S2 S3 : Finset ℝ²,
        S1 ⊆ S ∧ S2 ⊆ S ∧ S3 ⊆ S ∧
        Disjoint S1 S2 ∧ Disjoint S1 S3 ∧ Disjoint S2 S3 ∧
        ∃ T : Finset (S × S × S), ρ * (S.card : ℝ) ^ 2 ≤ T.card ∧
          (T : Set (S × S × S)).InjOn
            (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) ∧
          ∀ e ∈ T, (e.1 : ℝ²) ∈ S1 ∧ (e.2.1 : ℝ²) ∈ S2 ∧ (e.2.2 : ℝ²) ∈ S3 ∧
            line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
            (e.2.2 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] := by
  intro δ hδ
  refine ⟨δ / 27, div_pos hδ (by norm_num), 0, ?_⟩
  intro S _ _ hdense
  obtain ⟨T, hcard, hinj, hgeom⟩ := OMA.GeometryExtraction.extract_four_point_lines S
  have hdist : ∀ e ∈ T, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 := by
    intro e he
    exact ⟨(hgeom e he).1, (hgeom e he).2.1, (hgeom e he).2.2.1⟩
  obtain ⟨S1, S2, S3, hS1, hS2, hS3, hd12, hd13, hd23, U, hUT, hcount, hroles⟩ :=
    LTSRoles.separate_finset_triples S T hdist
  refine ⟨S1, S2, S3, hS1, hS2, hS3, hd12, hd13, hd23, U, ?_, ?_, ?_⟩
  · have hc : (T.card : ℝ) ≤ 27 * (U.card : ℝ) := by exact_mod_cast hcount
    have hd : δ * (S.card : ℝ) ^ 2 ≤ T.card := by rwa [hcard]
    nlinarith
  · intro e he e' he' hline
    exact hinj (hUT he) (hUT he') hline
  · intro e he
    obtain ⟨h1, h2, h3⟩ := hroles e he
    have hg := hgeom e (hUT he)
    exact ⟨h1, h2, h3, hg.2.2.2.1, hg.2.2.2.2⟩

end OMA.TripartiteExtraction
