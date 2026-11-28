/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.NoExtremal.CanonicalBigeodesicReflection
public import AhlbergHoffman.A2.PartF.Route.Anchoring.AnchoredInJumpReflect
public import AhlbergHoffman.A2.PartF.Stmt.PalmSystem

/-!
# The extremal Palm space under horizontal reflection

Reflection reverses the integer site order and
transports the selected bigeodesic without reversing its time parameter.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux

/-- Reflection transports the extremal space and its selection. -/
theorem Route.F569 (hF566 : Stmt.F566) (hF458 : Stmt.F458)
    (hF602 : Stmt.F602) (hF511 : Stmt.F511) : Stmt.F569 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc H₀ hH₀ X hX R hR q₀ hq₀
    Hv hHv Hr hHr Hc hHc Hs hHs J' hJl hJr C' hG hB O'
    hGp hGm hBp hBm hGnp hGnm hBnp hBnm X' hX' R' hR' hXe _
  obtain ⟨hv, hr, he⟩ := TwoSidedAux.reflData_eq hHv hHr hHc
  have hmp : MeasurePreserving Hc P P := by
    rw [he]
    exact TwoSidedAux.measurePreserving_configMap_gridHRefl hP
  obtain ⟨J₂, C₂, O₂, hl₂, hr₂, hg₂, hb₂, _, _, _, _, _, _, _, _, hj₂, hc₂, _⟩ :=
    hF602 P hP hμ hQ hC hJ hO Hv hHv Hr hHr Hc hHc Hs hHs
  have hjEq : J₂ = J' := by
    cases J₂ with
    | mk l r =>
      cases J' with
      | mk l' r' =>
        have hl : l = l' := hl₂.trans hJl.symm
        have hr : r = r' := hr₂.trans hJr.symm
        cases hl
        cases hr
        rfl
  have hcEq : C₂ = C' := by
    cases C₂ with
    | mk G B =>
      cases C' with
      | mk G' B' =>
        have hg : G = G' := funext fun r => funext fun ω => funext fun x =>
          (hg₂ r ω x).trans (hG r ω x).symm
        have hb : B = B' := funext fun r => funext fun ω => funext fun x => funext fun y =>
          (hb₂ r ω x y).trans (hB r ω x y).symm
        cases hg
        cases hb
        rfl
  have hJ' : IsChart P μ Q J' := hjEq ▸ hj₂
  have hC' : IsCanon P C' := hcEq ▸ hc₂
  have hcov := hF566 P hP hμ hQ hC hJ hO hc H₀ hH₀
    Hv hHv Hr hHr Hc hHc Hs hHs J' hJl hJr C' hG hB O'
    hGp hGm hBp hBm hGnp hGnm hBnp hBnm
  have hshift (ω : Config) (v : Vertex) :
      Hc (latticeShift (Hv v) ω) = latticeShift v (Hc ω) := by
    rw [he, hv, PartA.configMap_latticeShift _ TwoSidedAux.gridHRefl_add,
      TwoSidedAux.gridHRefl_symm_eq, TwoSidedAux.gridHRefl_gridHRefl]
  have hi := hF511 P hP hμ hQ hC hJ hc H₀ hH₀ hX hR
  have hi' := hF511 P hP hμ hQ hC' hJ' hc H₀ hH₀ hX' hR'
  have hext : ∀ᵐ ω ∂P, ∀ ρ : Slope,
      (ω, ρ) ∈ palmExt μ C' J' t₀ (H₀ : ℝ) O' X' R' ↔
        (Hc ω, Hs ρ) ∈ palmExt μ C J t₀ (H₀ : ℝ) O X R := by
    filter_upwards [hXe, hi', hmp.quasiMeasurePreserving.ae hi] with ω hx hi' hi ρ
    have hs := (hcov ω ρ).1
    by_cases hp : (ω, ρ) ∈ palmSpace μ C' J' t₀ (H₀ : ℝ)
    · have hbase (m : ℤ) :
          zIter (siteShift X') R' m (ω, ρ) ∈ palmSpace μ C' J' t₀ (H₀ : ℝ) \
            (palmIntPlus μ C' J' t₀ (H₀ : ℝ) O' ∪ palmIntMinus μ C' J' t₀ (H₀ : ℝ) O') ↔
          zIter (siteShift X) R (-m) (Hc ω, Hs ρ) ∈ palmSpace μ C J t₀ (H₀ : ℝ) \
            (palmIntPlus μ C J t₀ (H₀ : ℝ) O ∪ palmIntMinus μ C J t₀ (H₀ : ℝ) O) := by
        rw [hi' ρ hp m, hi (Hs ρ) (hs.mp hp) (-m), hx ρ hp m]
        have hh := hcov (latticeShift (Hv (X (Hc ω) (Hs ρ) (-m))) ω) ρ
        rw [hshift] at hh
        simp only [Set.mem_sdiff, mem_union]
        rw [hh.1, hh.2.1, hh.2.2]
      constructor
      · intro hz m
        simpa only [neg_neg] using (hbase (-m)).mp (hz (-m))
      · intro hz m
        exact (hbase m).mpr (hz (-m))
    · constructor
      · intro hz
        exact (hp (palmExt_subset_palmSpace hz)).elim
      · intro hz
        exact (hp (hs.mpr (palmExt_subset_palmSpace hz))).elim
  refine ⟨hext, ?_, ?_⟩
  · filter_upwards [hext, hmp.quasiMeasurePreserving.ae hq₀.1] with ω hext hs ρ hz
    have hq := hs (Hs ρ) ((hext ρ).mp hz)
    have ht := hF458 Hv hHv Hr hHr Hc hHc Hs hHs (Hc ω)
    have hcinv : Hc (Hc ω) = ω := by
      rw [he, TwoSidedAux.configMap_gridHRefl_gridHRefl]
    have hsinv := TwoSidedAux.Hs_Hs hHs
    have hbt : BusemannLinearTo ω (fun n : ℕ => Hv (q₀ (Hc ω, Hs ρ) n)) ρ := by
      simpa only [hr, hv, hcinv, hsinv] using (ht.2.2.2.2 _ (Hs ρ)).2 hq.2
    refine ⟨mem_Qbi₀.mpr ⟨?_, ?_, ?_, ρ, (palmExt_subset_palmSpace hz).1, hbt⟩, hbt⟩
    · rw [Qbi.zero hq.1, hv]
      rfl
    · exact (show Function.Injective Hv from hv ▸ TwoSidedAux.gridHRefl.injective).comp
        (Qbi.injective hq.1)
    · simpa only [hcinv] using (ht.2.2.1 _).2 (Qbi.isBigeodesic hq.1)
  · intro n
    have hvMeas : Measurable Hv := by
      rw [hv]
      exact measurable_of_countable _
    have hsMeas : Measurable Hs := by
      have heq : Hs = fun ρ : Slope => ρ.comp TwoSidedAux.planeHL :=
        funext fun ρ => ContinuousLinearMap.ext fun u => hHs ρ u
      rw [heq]
      exact ((ContinuousLinearMap.compL ℝ Plane Plane ℝ).flip TwoSidedAux.planeHL).continuous.measurable
    exact hvMeas.comp ((hq₀.2 n).comp
      ((hmp.measurable.comp measurable_fst).prodMk (hsMeas.comp measurable_snd)))

end AhlbergHoffman.A2.PartF
