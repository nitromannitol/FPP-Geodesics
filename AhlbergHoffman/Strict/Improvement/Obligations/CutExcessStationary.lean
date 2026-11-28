/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.IsIIDWeights
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Strict.Statements.WeightEssInf
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.IdentDistrib
public import AhlbergHoffman.Strict.Improvement.Core.Access
public import AhlbergHoffman.Strict.Improvement.Core.Swap
public import AhlbergHoffman.Strict.Improvement.Obligations.CutExcessStationaryAuxMeas
public import AhlbergHoffman.Strict.Improvement.Obligations.CutExcessStationaryAuxCov

/-!
# Translation covariance of the access field and the cut excess

Source: Part V, Section 7.3 ("All tests commute with integer cell translations."), Part V, Section 7 ("Integer translations in these
coordinates preserve the joint law and the row mesh, since `s = 8000σ` and `1 = q_s σ`"), Part V, Section 7.1 ("on each translate of
`S ℤ²` the variables are iid"). The process `δ ↦ (Y_{z+δ}, E_{z+δ}, selected indices at z+δ)`, `δ ∈ ℤ²`, with `Y = accessField`,
`E = cutExcess` for the access parameters `ap` (the selected index of each of the four faces determines the selected
wall: `selectedWall = candidateWall b face (selectedIndex …)`), has the same law, as a random element of
`ℤ² → ℝ × ℝ≥0∞ × (Face → ℕ)` with the product sigma-field, for every base point `z`. This is the joint law statement
that gives `accessJ_iid` the identical distribution of `J_z = Y_z + c + 2 ∑_{|b-z|_∞ ≤ 3K} E_b` (a measurable
function of this process) on a translate, in the form of `accessField_iid`. Measurability of every coordinate is part of
the claim (`IdentDistrib` includes it).
Proof outline (≈ 350 lines): for `Δ = z' - z` let `w = n (Δ₁ A + Δ₂ B)` (a lattice vector since `q ∣ n`) and `T` the
measure-preserving map of the world law that translates every input by `w` (`Bridge.edgeShift`, `PrivateField.shift`)
and permutes the labels of the grid roads by `(false, j) ↦ (false, j - Δ₂)`, `(true, i) ↦ (true, i - Δ₁)`, all preserving the
product law (`prepare_law`, `worldLaw_map_restrict` for the relabelling). Almost surely, using unit-period covariance of
the rules along their own direction (`AdmissibleRoad.covariance`) and the translation of marked gauges (`markedGauge_translate`),
`Y_{z'+δ}(Tx) = Y_{z+δ}(x)`, `E_{z'+δ}(Tx) = E_{z+δ}(x)` and the selected indices agree, for all `δ` at once
(countably many).
Uniform over the initial direction neighborhoods (Part V, Section 7): `δ₀` and `r₀₀` precede the geometry.
The proofs of the main theorems do not use it. Companion: `cutExcess_local` (locality).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- The process of access fields, cut excesses and selected indices is stationary under integer translations
(Part V, Section 7.3). Uniform over the initial direction neighborhoods (Part V, Section 7). -/
theorem cutExcess_stationary
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ s : ℚ, ∃ r₀₀ : ℕ, ∀ r₀ : ℕ, r₀₀ ≤ r₀ → ∀ ap : AccessParams, 4 < ap.m → ap.H = 4 * (ap.m + 2) →
      20 * (ap.H + r₀ + 10) < ap.K → ap.rObs = 4 * ap.K + 2 * r₀ + 10 → Even ap.S →
      100 * (ap.rObs + r₀) < ap.S →
      ∀ g : RoadGeometry f, g.s = s → NearFaceEndpoints δ₀ g →
      ∃ q N : ℕ+, ∀ n : ℕ+, (q : ℕ) ∣ (n : ℕ) → N ≤ n → ∀ π : RoadPair P g n, ∀ z z' : ℤ × ℤ,
        letI : MeasurableSpace (World π.U (Bool × ℤ)) := worldMeasurableSpace π.U (Bool × ℤ)
        IdentDistrib
          (fun x (δ : ℤ × ℤ) => (accessField π ap.S ap.rObs (z + δ) x, cutExcess π ap (z + δ) x,
            fun face : Face => selectedIndex π ap (z + δ) face x))
          (fun x (δ : ℤ × ℤ) => (accessField π ap.S ap.rObs (z' + δ) x, cutExcess π ap (z' + δ) x,
            fun face : Face => selectedIndex π ap (z' + δ) face x))
          (worldLaw P π.U (Bool × ℤ)) (worldLaw P π.U (Bool × ℤ)) := by
  refine ⟨1, one_pos, fun _ => ⟨0, fun _ _ ap _ _ _ _ _ _ g _ _ => ?_⟩⟩
  obtain ⟨q, hq⟩ := GridCornerPotentialMeanAux.exists_lattice_period g
  refine ⟨q, 1, fun n hqn _ π z z' => ?_⟩
  obtain ⟨a, b, ha, hb⟩ := hq n hqn
  let := worldMeasurableSpace π.U (Bool × ℤ)
  let process := fun (c : ℤ × ℤ) (x : World π.U (Bool × ℤ)) (δ : ℤ × ℤ) =>
    (accessField π ap.S ap.rObs (c + δ) x, cutExcess π ap (c + δ) x,
      fun face : Face => selectedIndex π ap (c + δ) face x)
  have hm (c : ℤ × ℤ) : Measurable (process c) := by
    apply measurable_pi_iff.2
    intro δ
    exact (AccessFieldIidAux.measurable_accessField π ap.S ap.rObs (c + δ)).prodMk
      ((CutExcessStationaryAux.measurable_cutExcess π ap (c + δ)).prodMk
        (measurable_pi_iff.2 fun face =>
          CutExcessStationaryAux.measurable_selectedIndex π ap (c + δ) face))
  have hΦ := AccessFieldIidAux.measurePreserving_transform (P := P) F hPF a b z z' π.U
  have hae : process z =ᵐ[worldLaw P π.U (Bool × ℤ)]
      process z' ∘ AccessFieldIidAux.transform a b z z' π.U := by
    filter_upwards
      [CutExcessStationaryAux.ae_accessField_transform_all F hPF p hp hMoment hAtom hμ
        π ha hb ap z z',
       CutExcessStationaryAux.ae_cutExcess_selectedIndex_transform F hPF p hp hMoment hAtom hμ
        π ha hb ap z z'] with x hY hE
    funext δ
    exact Prod.ext (hY δ) (Prod.ext (hE δ).1 (funext (hE δ).2))
  refine ⟨(hm z).aemeasurable, (hm z').aemeasurable, ?_⟩
  change Measure.map (process z) _ = Measure.map (process z') _
  calc
    Measure.map (process z) (worldLaw P π.U (Bool × ℤ)) =
        Measure.map (process z' ∘ AccessFieldIidAux.transform a b z z' π.U)
          (worldLaw P π.U (Bool × ℤ)) := Measure.map_congr hae
    _ = Measure.map (process z')
        (Measure.map (AccessFieldIidAux.transform a b z z' π.U)
          (worldLaw P π.U (Bool × ℤ))) :=
      (Measure.map_map (hm z') hΦ.measurable).symm
    _ = Measure.map (process z') (worldLaw P π.U (Bool × ℤ)) := by rw [hΦ.map_eq]

end AhlbergHoffman.Strict.Improvement
