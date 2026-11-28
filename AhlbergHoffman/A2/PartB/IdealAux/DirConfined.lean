/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.IdealAux.DirConfinedDichotomy
public import AhlbergHoffman.A2.PartB.IdealAux.DirConfinedFrame

/-! # The deterministic direction set of the rooted infimum, using confined late witnesses

The premises are `LateConfinedStmt`, the conclusions on the common direction set of a canonical family
and the end order of canonical families used by the late-witness lemma, and the
rooted-infimum environment of the ideal cut. The ideal bit is retained; the geometric proof works
for either bit without using its value.
-/

@[expose] public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.PartB.Ideal

open B07

/-- The selected family's direction set is deterministic, simultaneously at every root,
conditional on confined late witnesses and the canonical-family inputs (common direction set, end order).
The additional environment premise consists of the reference and rooted-infimum data already
present in the ideal cut; no planar direction-convexity premise is assumed. -/
theorem exists_dir_set_confined (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {q qU : Plane →L[ℝ] ℝ} (hqU : ∀ x : Plane, qU x = q (planeRot (planeRot (planeRot x))))
    {FL FU : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hL : IsCanonicalFamily P FL q)
    (hU : IsCanonicalFamily P FU qU)
    {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hG : Measurable G)
    (hRay : ∀ᵐ ω ∂P, ∀ x, G ω x ∈ rays ω x)
    (hsect : ∀ᵐ ω ∂P, ∀ x, EndsIcc (FL ω x) (FU ω x) (G ω x))
    (hGcov : ∀ᵐ ω ∂P, ∀ x z : ℤ × ℤ,
      G (latticeShift z ω) x = fun k => G ω (x + z) k - z)
    (hcompat : ∀ᵐ ω ∂P, ∀ x i k, G ω (G ω x i) k = G ω x (i + k))
    {𝒰 : Config → Set (ℕ → ℤ × ℤ)}
    {FE : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (henv : ∀ᵐ ω ∂P, CompatEnv ω (𝒰 ω) (FL ω) (FU ω) (FE ω) (G ω))
    (hB04 : LateConfinedStmt P FL FU)
    (hA17 : ∀ (μ : PlaneNorm), IsShapeNorm P μ → ∀ {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
      {r : Plane →L[ℝ] ℝ}, IsCanonicalFamily P G r →
      ∃ K ⊆ contactArc μ r, IsCompact K ∧ IsConnected K ∧ ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, dir (G ω x) = K)
    (hA21 : ∀ {G₁ G₂ G₃ : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {r₁ r₂ r₃ : Plane →L[ℝ] ℝ},
      IsCanonicalFamily P G₁ r₁ → IsCanonicalFamily P G₂ r₂ → IsCanonicalFamily P G₃ r₃ →
      ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, EndsCCW (G₁ ω x) (G₂ ω x) (G₃ ω x) ↔ SlopeCCW r₁ r₂ r₃) :
    ∃ K : Set Plane, K.Nonempty ∧ IsCompact K ∧ IsConnected K ∧
      ∀ᵐ ω ∂P, ∀ x, dir (G ω x) = K := by
  classical
  obtain ⟨A, hSetup⟩ := exists_setup_of_A17_A21 P hP hqU hL hU hA17 hA21
  let T : Set (ℕ × ℚ) := {i | confinedBallIdx A i ∧
    ∀ᵐ ω ∂P, ∀ x, G ω x ∈ hitSet (ballFam i)}
  have key : ∀ i, ∀ᵐ ω ∂P, confinedBallIdx A i →
      ∀ x, (G ω x ∈ hitSet (ballFam i) ↔ i ∈ T) := by
    intro i
    by_cases hi : confinedBallIdx A i
    · rcases ae_hit_dichotomy_confined P hP hB04 henv hG hRay hsect hGcov hcompat hSetup hi
        with h | h
      · filter_upwards [h] with ω hω _ x
        exact ⟨fun _ => ⟨hi, h⟩, fun _ => hω x⟩
      · filter_upwards [h] with ω hω _ x
        exact ⟨fun hx => absurd hx (hω x), fun hT => absurd hT.2 (by
          intro hall
          obtain ⟨ω', h1, h2⟩ := (hall.and h).exists
          exact h2 0 (h1 0))⟩
    · exact Eventually.of_forall fun _ h => absurd h hi
  have hall : ∀ᵐ ω ∂P, ∀ i, confinedBallIdx A i →
      ∀ x, (G ω x ∈ hitSet (ballFam i) ↔ i ∈ T) := by
    rw [ae_all_iff]
    exact key
  obtain ⟨ω₀, hpat₀, hS₀, hr₀, hs₀⟩ := (hall.and (hSetup.and (hRay.and hsect))).exists
  obtain ⟨hne, hc, hcon⟩ := PartA.dir_nonempty_isCompact_isConnected_aux hS₀.metric (hr₀ 0)
  refine ⟨dir (G ω₀ 0), hne, hc, hcon, ?_⟩
  filter_upwards [hall, hSetup, hRay, hsect] with ω hpat hS hr hs x
  apply eq_of_confined_hit_pattern A
    (PartA.dir_nonempty_isCompact_isConnected_aux hS.metric (hr x)).2.1 hc
    (west_not_mem_dir A (fun _ hu => dir_east_of_sector hS (hr x) (hs x) hu))
    (west_not_mem_dir A (fun _ hu => dir_east_of_sector hS₀ (hr₀ 0) (hs₀ 0) hu))
  intro i hi
  change G ω x ∈ hitSet (ballFam i) ↔ G ω₀ 0 ∈ hitSet (ballFam i)
  exact (hpat i hi x).trans (hpat₀ i hi 0).symm

end AhlbergHoffman.A2.PartB.Ideal
