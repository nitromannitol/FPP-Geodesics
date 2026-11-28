/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.JumpFlux.PoincareOscillationLower
public import AhlbergHoffman.A2.PartF.Route.ConeConfinement.BasicHomeomorph

/-!
# The supremum formula for jumps

The two one-sided limits control all nearby
canonical values, including the value at a net point. Compactness
bounds short-pair oscillations by the largest jump; approaching a jump from
both sides gives the reverse inequality. The variation bound for canonical cocycles supplies all boundedness facts.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology
namespace AhlbergHoffman.A2.PartF
namespace JumpFluxAux
open PartB.CornerFlux

theorem canonical_pair_bound {μ : PlaneNorm} {Q : Set Slope}
    {C : Canon} {J : Chart} {ω : Config}
    (hv : ∀ (x y : Vertex) (k : ℕ) (q : ℕ → Slope), (∀ i ≤ k, q i ∈ Q ∩ J.arc μ) →
      (∀ i < k, Chart.r (q i) < Chart.r (q (i + 1))) →
        ∑ i ∈ Finset.range k, |C.B (q (i + 1)) ω x y - C.B (q i) ω x y| ≤
          4 * (passageTime ω x y : ℝ))
    (x y : Vertex) (q₁ : Slope) (h₁ : q₁ ∈ Q ∩ J.arc μ) (q₂ : Slope) (h₂ : q₂ ∈ Q ∩ J.arc μ)
    (hlt : Chart.r q₁ < Chart.r q₂) :
    |C.B q₂ ω x y - C.B q₁ ω x y| ≤ 4 * (passageTime ω x y : ℝ) := by
  have hh := hv x y 1 (fun i => if i = 0 then q₁ else q₂)
    (by intro i hi; by_cases h : i = 0 <;> simp [h, h₁, h₂])
    (by
      intro i hi
      have hi0 : i = 0 := by omega
      subst i
      simpa using hlt)
  simpa using hh

theorem mem_chart_int_of_coordinate {μ : PlaneNorm} {J : Chart} {s : Slope}
    (hs : s ∈ J.arc μ) (hl : Chart.r J.ρl < Chart.r s) (hr : Chart.r s < Chart.r J.ρr) :
    s ∈ J.int μ := by
  rcases hs with ⟨hsupp, h | h | h⟩
  · subst s
    exact False.elim (lt_irrefl _ hl)
  · subst s
    exact False.elim (lt_irrefl _ hr)
  · exact ⟨hsupp, h⟩

end JumpFluxAux
open PartB.CornerFlux JumpFluxAux

theorem Route.F532 (hF530 : Stmt.F530) (hF531 : Stmt.F531) (hF218 : Stmt.F218)
    (hF231 : Stmt.F231) : Stmt.F532 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO
  filter_upwards [hF530 P hP hμ hQ hC hJ hO, hF531 P hP hμ hQ hC hJ,
    hF218 P hP hμ hQ hC hJ hO, hO] with ω hs hv heq hside
  intro x y a b ha hab hb
  classical
  let U := Q ∩ J.arc μ
  let f : Slope → ℝ := fun q => C.B q ω x y
  let B : ℝ := 4 * (passageTime ω x y : ℝ)
  have hB : 0 ≤ B := by positivity
  have hf : ∀ q₁ ∈ U, ∀ q₂ ∈ U, Chart.r q₁ < Chart.r q₂ → |f q₂ - f q₁| ≤ B :=
    canonical_pair_bound hv x y
  let V : Set ℝ := {d | ∃ ρ ∈ slopeSet P ∩ J.int μ, (a : ℝ) < Chart.r ρ ∧ Chart.r ρ < b ∧
    d = |O.Bp ρ ω x y - O.Bm ρ ω x y|}
  let W : Set ℝ := {d | ∃ a' b' : ℚ, (a : ℝ) < a' ∧ (a' : ℝ) < b' ∧ (b' : ℝ) < b ∧
    d = ⨅ k : ℕ, sSup (shortPairValues U f a' b' k)}
  change sSup V = sSup W
  have hV0 : 0 ≤ sSup V := by
    apply Real.sSup_nonneg
    rintro d ⟨ρ, _, _, _, rfl⟩
    exact abs_nonneg _
  have hW0 : 0 ≤ sSup W := by
    apply Real.sSup_nonneg
    rintro d ⟨a', b', _, _, _, rfl⟩
    exact Real.iInf_nonneg fun k => shortPairSup_nonneg U f a' b' k
  have hacc (ρ : Slope) (hρ : ρ ∈ slopeSet P ∩ J.int μ)
      (hne : |O.Bp ρ ω x y - O.Bm ρ ω x y| ≠ 0) :
      ρ ∈ accLeft μ (slopeSet P) Q J ∩ accRight μ (slopeSet P) Q J := by
    have hjump : ρ ∈ jumpSet P μ J O ω := by
      refine ⟨hρ.1, hρ.2, ?_⟩
      intro he
      apply hne
      rw [congrFun (congrFun he x) y, sub_self, abs_zero]
    exact ⟨(hs hjump).1.2, (hs hjump).2⟩
  have hsize (ρ : Slope) (hρ : ρ ∈ slopeSet P ∩ J.int μ) :
      |O.Bp ρ ω x y - O.Bm ρ ω x y| ≤ B := by
    by_cases hzero : |O.Bp ρ ω x y - O.Bm ρ ω x y| = 0
    · simpa only [hzero] using hB
    · have hac := hacc ρ hρ hzero
      exact (jump_le_shortPairSup (by linarith : Chart.r ρ - 1 < Chart.r ρ)
        (by linarith : Chart.r ρ < Chart.r ρ + 1) hac
        ((hside ρ hρ x y).1.1 hac.2).2.1 ((hside ρ hρ x y).2.1 hac.1).2.1 hf 0).trans
        (shortPairSup_le hB hf 0)
  have hVbd : BddAbove V := by
    refine ⟨B, ?_⟩
    rintro d ⟨ρ, hρ, _, _, rfl⟩
    exact hsize ρ hρ
  have hWbd : BddAbove W := by
    refine ⟨B, ?_⟩
    rintro d ⟨a', b', _, _, _, rfl⟩
    exact (ciInf_le ⟨0, by rintro _ ⟨k, rfl⟩; exact shortPairSup_nonneg ..⟩ 0).trans
      (shortPairSup_le hB hf 0)
  apply le_antisymm
  · apply Real.sSup_le _ hW0
    rintro d ⟨ρ, hρ, hρa, hρb, rfl⟩
    by_cases hzero : |O.Bp ρ ω x y - O.Bm ρ ω x y| = 0
    · simpa only [hzero] using hW0
    have hac := hacc ρ hρ hzero
    obtain ⟨a', haa, haρ⟩ := exists_rat_btwn hρa
    obtain ⟨b', hρb', hbb⟩ := exists_rat_btwn hρb
    have hab' : (a' : ℝ) < b' := haρ.trans hρb'
    apply le_trans _ (le_csSup hWbd (show (⨅ k : ℕ, sSup (shortPairValues U f a' b' k)) ∈ W from
      ⟨a', b', haa, hab', hbb, rfl⟩))
    apply le_ciInf
    intro k
    exact jump_le_shortPairSup haρ hρb' hac ((hside ρ hρ x y).1.1 hac.2).2.1
      ((hside ρ hρ x y).2.1 hac.1).2.1 hf k
  · apply Real.sSup_le _ hV0
    rintro d ⟨a', b', haa, _, hbb, rfl⟩
    have hK := (PartA.isCompact_slopeSet P hP).inter_right
      (ConeConfinementAux.chart_arc_compact_preconnected hJ.2.2.2.1 hJ.2.2.2.2.1).1.isClosed
    obtain ⟨hinj, _⟩ := chart_coordinate_bounds_injective hF231 hJ
    apply inf_shortPairSup_le_of_compact hK
      (fun q hq => ⟨hQ.1 hq.1, hq.2⟩) (hinj.mono inter_subset_right) hV0
    intro t ht hta htb ε hε
    have hta' : (a : ℝ) < Chart.r t := haa.trans_le hta
    have htb' : Chart.r t < b := htb.trans_lt hbb
    have htint := mem_chart_int_of_coordinate ht.2 (ha.trans_lt hta') (htb'.trans_le hb)
    have hts : t ∈ slopeSet P ∩ J.int μ := ⟨ht.1, htint⟩
    have hcanon : t ∈ Q → O.Bp t ω x y = C.B t ω x y := by
      intro htQ
      exact (heq t ⟨Or.inr htQ, htint⟩ x y).2.2.1
    obtain ⟨l, u, hl, hu, hloc⟩ := nearby_canonical_pair_bound hts hinj (hside t hts x y) hcanon hε
    refine ⟨l, u, hl, hu, fun q₁ hq₁ q₂ hq₂ hl₁ hu₁ hl₂ hu₂ => ?_⟩
    have hjs : |O.Bp t ω x y - O.Bm t ω x y| ≤ sSup V :=
      le_csSup hVbd ⟨t, hts, hta', htb', rfl⟩
    have hh := hloc q₁ hq₁ q₂ hq₂ hl₁ hu₁ hl₂ hu₂
    linarith

end AhlbergHoffman.A2.PartF
