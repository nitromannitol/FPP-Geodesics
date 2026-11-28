/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.NoExtremal.WlogIntPlusSpace
public import AhlbergHoffman.A2.PartF.Stmt.PalmSystem

/-!
# The extremal Palm space under a half turn

Identify the two integer orbits
by reversing their indices, then reverse and negate the selected bigeodesic.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace NoExtremalAux

/-- Half turns commute with translations with the opposite translation vector. -/
theorem halfTurn_latticeShift {ι : Config → Config}
    (hι : ∀ ω, ι ω = rotateConfig (rotateConfig ω)) (ω : Config) (v : Vertex) :
    ι (latticeShift (-v) ω) = latticeShift v (ι ω) := by
  rw [hι, halfTurn_config, hι, halfTurn_config,
    PartA.configMap_latticeShift gridHalfTurn
      (fun x y => by simp only [gridHalfTurn_apply, neg_add])]
  simp only [gridHalfTurn_symm_apply, neg_neg]

/-- The defining equations identify the transported canonical specification. -/
theorem isCanon_halfTurn_of_eq (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {C C' : Canon} (hC : IsCanon P C) {ι : Config → Config}
    (hι : ∀ ω, ι ω = rotateConfig (rotateConfig ω))
    (hG : ∀ r ω x, C'.G r ω x = fun n => -(C.G (-r) (ι ω) (-x) n))
    (hB : ∀ r ω x y, C'.B r ω x y = C.B (-r) (ι ω) (-x) (-y)) : IsCanon P C' := by
  have he : C' = {
      G := fun r ω x n => -(C.G (-r) (ι ω) (-x) n)
      B := fun r ω x y => C.B (-r) (ι ω) (-x) (-y)} := by
    cases C' with
    | mk G B =>
      have hg : G = fun r ω x n => -(C.G (-r) (ι ω) (-x) n) := funext fun r =>
        funext fun ω => funext fun x => hG r ω x
      have hb : B = fun r ω x y => C.B (-r) (ι ω) (-x) (-y) := funext fun r =>
        funext fun ω => funext fun x => funext fun y => hB r ω x y
      cases hg
      cases hb
      rfl
  rw [he]
  exact isCanon_halfTurn P hP hC hι

end NoExtremalAux
open NoExtremalAux

/-- The extremal space and its selection transport under a half turn. -/
theorem Route.F563 (hF560 : Stmt.F560) (hF511 : Stmt.F511)
    (hF138 : Stmt.F138) : Stmt.F563 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc H₀ hH₀ X hX R hR q₀ hq₀
    ι hι C' hG hB O' hGp hGm hBp hBm hGnp hGnm hBnp hBnm X' hX' R' hR' hXe _
  have hmp := halfTurn_preserving hP hι
  have hinv := halfTurn_involutive hι
  have hC' := isCanon_halfTurn_of_eq P hP hC hι hG hB
  have hcov := (hF560 P hP hμ hQ hC hJ hO hc H₀ hH₀ ι hι C' hG hB O'
    hGp hGm hBp hBm hGnp hGnm hBnp hBnm).2
  have hcovs : ∀ᵐ ω ∂P, ∀ x : Vertex, ∀ ρ : Slope,
      ((latticeShift x ω, ρ) ∈ palmSpace μ C' J t₀ (H₀ : ℝ) ↔
        (ι (latticeShift x ω), ρ) ∈ palmSpace μ C J t₀ (H₀ : ℝ)) ∧
      ((latticeShift x ω, ρ) ∈ palmIntPlus μ C' J t₀ (H₀ : ℝ) O' ↔
        (ι (latticeShift x ω), ρ) ∈ palmIntMinus μ C J t₀ (H₀ : ℝ) O) ∧
      ((latticeShift x ω, ρ) ∈ palmIntMinus μ C' J t₀ (H₀ : ℝ) O' ↔
        (ι (latticeShift x ω), ρ) ∈ palmIntPlus μ C J t₀ (H₀ : ℝ) O) := by
    apply ae_all_iff.mpr
    intro x
    have hm : MeasurePreserving (latticeShift x) P P := by
      rw [latticeShift_eq_shift]
      exact hP.ergodic.1.measurePreserving_shift x
    filter_upwards [hm.quasiMeasurePreserving.ae hcov] with ω hω ρ
    exact hω.2.2.2 ρ
  have hiter := hF511 P hP hμ hQ hC hJ hc H₀ hH₀ hX hR
  have hiter' := hF511 P hP hμ hQ hC' hJ hc H₀ hH₀ hX' hR'
  have hext : ∀ᵐ ω ∂P, ∀ ρ : Slope,
      (ω, ρ) ∈ palmExt μ C' J t₀ (H₀ : ℝ) O' X' R' ↔
        (ι ω, ρ) ∈ palmExt μ C J t₀ (H₀ : ℝ) O X R := by
    filter_upwards [hcov, hcovs, hXe, hiter', hmp.quasiMeasurePreserving.ae hiter]
      with ω hb hbs hx hi' hi ρ
    have hs := (hb.2.2.2 ρ).1
    by_cases hp : (ω, ρ) ∈ palmSpace μ C' J t₀ (H₀ : ℝ)
    · have hbase (m : ℤ) :
          zIter (siteShift X') R' m (ω, ρ) ∈ palmSpace μ C' J t₀ (H₀ : ℝ) \
            (palmIntPlus μ C' J t₀ (H₀ : ℝ) O' ∪ palmIntMinus μ C' J t₀ (H₀ : ℝ) O') ↔
          zIter (siteShift X) R (-m) (ι ω, ρ) ∈ palmSpace μ C J t₀ (H₀ : ℝ) \
            (palmIntPlus μ C J t₀ (H₀ : ℝ) O ∪ palmIntMinus μ C J t₀ (H₀ : ℝ) O) := by
        rw [hi' ρ hp m, hi ρ (hs.mp hp) (-m)]
        have hh := hbs (X' ω ρ m) ρ
        rw [hx ρ hp m, halfTurn_latticeShift hι] at hh
        rw [hx ρ hp m]
        simp only [Set.mem_sdiff, mem_union]
        rw [hh.1, hh.2.1, hh.2.2, or_comm]
      constructor
      · intro hz m
        have hh := (hbase (-m)).mp (hz (-m))
        simpa only [neg_neg] using hh
      · intro hz m
        exact (hbase m).mpr (hz (-m))
    · constructor
      · intro hz
        exact (hp (palmExt_subset_palmSpace hz)).elim
      · intro hz
        exact (hp (hs.mpr (palmExt_subset_palmSpace hz))).elim
  refine ⟨hext, ?_, ?_⟩
  · filter_upwards [hext, hmp.quasiMeasurePreserving.ae hq₀.1,
      hmp.quasiMeasurePreserving.ae (hF138 P hP hμ hQ)] with ω he hs hr ρ hz
    have hq := hs ρ ((he ρ).mp hz)
    have hop := fun q hqi hqb ρ hbl => (hr q hqi hqb ρ hbl).2.1.1
    have ht := reverseNeg_mem_Qbi₀ hι hop hq.1 hq.2
      (palmExt_subset_palmSpace ((he ρ).mp hz)).1
    rw [hinv ω, neg_zero] at ht
    exact ht
  · intro n
    exact ((hq₀.2 (-n)).comp (hmp.measurable.comp measurable_fst |>.prodMk measurable_snd)).neg

end AhlbergHoffman.A2.PartF
