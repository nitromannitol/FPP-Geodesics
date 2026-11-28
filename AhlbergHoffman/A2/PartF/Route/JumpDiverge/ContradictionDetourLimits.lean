/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.JumpDiverge.BinAndPrefixCocycle
public import AhlbergHoffman.A2.PartF.Stmt.PalmSystem
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Divergence from nonsummability

Transfer the full translated
cocycle event to the Palm measure and use nonnegative partial sums.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux

theorem Route.F556 (hF872 : Stmt.F872) (hF874 : Stmt.F874) (hF506 : Stmt.F506)
    (hF546 : Stmt.F546) : Stmt.F556 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc H₀ hH₀ hA X hX R hR Q₀ hQ₀ Y hY
  let φ : Config × Slope → ℝ := fun z =>
    O.Bp z.2 z.1 (Y z.1 z.2 (-1)) 0 - O.Bm z.2 z.1 (Y z.1 z.2 (-1)) 0
  let T : Config × Slope → Config × Slope := fun z =>
    (latticeShift (Y z.1 z.2 (-1)) z.1, z.2)
  have hφ := hF872 P hP hμ hQ hC hJ hO hc H₀ hH₀ hX hR hY φ (fun _ => rfl)
  have htrans : ∀ᵐ ω ∂P, ∀ u : Vertex, ∀ ρ : Slope,
      (latticeShift u ω, ρ) ∈ palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R →
      0 ≤ φ (latticeShift u ω, ρ) := by
    have hall := ae_all_iff.2 fun u => (hP.ergodic.1 u).quasiMeasurePreserving.ae hφ
    filter_upwards [hall] with ω hω u ρ hρ
    exact (hω u ρ hρ).1
  have hac := (hF506 P hP hμ hQ hC hJ hc H₀ hH₀ hA hQ₀).2.2.2.2.2.2
  have transfer : ∀ {Ψ : Config → Prop}, (∀ᵐ ω ∂P, Ψ ω) → ∀ᵐ z ∂Q₀, Ψ z.1 :=
    fun h => ae_of_ae_map measurable_fst.aemeasurable (hac.ae_le h)
  have hnull := hF874 P hP hμ hQ hC hJ hO hc H₀ hH₀ hA hX hR hQ₀ hY φ (fun _ => rfl)
  have hnot : ∀ᵐ z ∂Q₀, ¬(z ∈ palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R ∧
      Summable (fun m : ℕ => φ (T^[m] z))) := measure_eq_zero_iff_ae_notMem.mp hnull
  filter_upwards [transfer hφ, transfer htrans,
    transfer (hF546 P hP hμ hQ hC hJ hO hc H₀ hH₀ hX hR hY), hnot]
    with z hz ht hy hn
  intro hmem
  obtain ⟨he, hs⟩ := hy z.2 hmem
  have hstay := fun m => (hs m).1
  have hshift := fun m => (hs m).2
  have hnonneg (m : ℕ) : 0 ≤ φ (T^[m] z) := by
    obtain ⟨ω, ρ⟩ := z
    rw [show T^[m] (ω, ρ) = (latticeShift (Y ω ρ (-(m : ℤ))) ω, ρ) from
      JumpDivergeAux.iterate_backShift he.1 hshift m]
    exact ht _ ρ (hstay _)
  have hlim := (not_summable_iff_tendsto_nat_atTop_of_nonneg hnonneg).mp
    (fun hs => hn ⟨hmem, hs⟩)
  have hresult : Tendsto (fun m : ℕ => O.Bp z.2 z.1 (Y z.1 z.2 (-(m : ℤ))) 0 - O.Bm z.2 z.1 (Y z.1 z.2 (-(m : ℤ))) 0) atTop atTop := by
    exact hlim.congr (fun m => ((hz z.2 hmem).2 m).symm)
  exact hresult

theorem Route.F557 (hF548 : Stmt.F548) (hF555 : Stmt.F555) (hF556 : Stmt.F556) (hF506 : Stmt.F506)
    (hF546 : Stmt.F546) : Stmt.F557 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc H₀ hH₀ hA X hX R hR Q₀ hQ₀ Y hY
  let φ : Config × Slope → ℝ := fun z =>
    O.Bp z.2 z.1 0 (Y z.1 z.2 1) - O.Bm z.2 z.1 0 (Y z.1 z.2 1)
  let T := siteShift Y
  have hφ := hF548 P hP hμ hQ hC hJ hO hc H₀ hH₀ hX hR hY φ (fun _ => rfl)
  have htrans : ∀ᵐ ω ∂P, ∀ u : Vertex, ∀ ρ : Slope,
      (latticeShift u ω, ρ) ∈ palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R →
      0 ≤ φ (latticeShift u ω, ρ) := by
    have hall := ae_all_iff.2 fun u => (hP.ergodic.1 u).quasiMeasurePreserving.ae hφ
    filter_upwards [hall] with ω hω u ρ hρ
    exact (hω u ρ hρ).1
  have hac := (hF506 P hP hμ hQ hC hJ hc H₀ hH₀ hA hQ₀).2.2.2.2.2.2
  have transfer : ∀ {Ψ : Config → Prop}, (∀ᵐ ω ∂P, Ψ ω) → ∀ᵐ z ∂Q₀, Ψ z.1 :=
    fun h => ae_of_ae_map measurable_fst.aemeasurable (hac.ae_le h)
  have hnull := hF555 P hP hμ hQ hC hJ hO hc H₀ hH₀ hA hX hR hQ₀ hY φ (fun _ => rfl)
  have hnot : ∀ᵐ z ∂Q₀, ¬(z ∈ palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R ∧
      Summable (fun m : ℕ => φ (T^[m] z))) := measure_eq_zero_iff_ae_notMem.mp hnull
  have hback := hF556 P hP hμ hQ hC hJ hO hc H₀ hH₀ hA hX hR hQ₀ hY
  filter_upwards [transfer hφ, transfer htrans,
    transfer (hF546 P hP hμ hQ hC hJ hO hc H₀ hH₀ hX hR hY), hnot, hback]
    with z hz ht hy hn hb
  intro hmem
  obtain ⟨he, hs⟩ := hy z.2 hmem
  have hstay := fun m => (hs m).1
  have hshift := fun m => (hs m).2
  have hnonneg (m : ℕ) : 0 ≤ φ (T^[m] z) := by
    obtain ⟨ω, ρ⟩ := z
    rw [show T^[m] (ω, ρ) = (latticeShift (Y ω ρ (m : ℤ)) ω, ρ) from
      JumpDivergeAux.iterate_siteShift he.1 hshift m]
    exact ht _ ρ (hstay _)
  have hlim := (not_summable_iff_tendsto_nat_atTop_of_nonneg hnonneg).mp
    (fun hs => hn ⟨hmem, hs⟩)
  have hresult : Tendsto (fun m : ℕ => O.Bp z.2 z.1 0 (Y z.1 z.2 (m : ℤ)) - O.Bm z.2 z.1 0 (Y z.1 z.2 (m : ℤ))) atTop atTop := by
    exact hlim.congr (fun m => ((hz z.2 hmem).2 m).symm)
  exact ⟨hresult, hb hmem⟩

end AhlbergHoffman.A2.PartF
