/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.LateAux.AssemblyAeCase2
public import AhlbergHoffman.A2.PartB.LateAux.Roots
public import AhlbergHoffman.A2.PartB.LateAux.Frame.ExistsFrame
public import AhlbergHoffman.A2.Statements.Main.ShapeTheorem
public import AhlbergHoffman.A2.Surface.SlopeCCW
public import AhlbergHoffman.A2.Statements.LatticeSymmetry
public import AhlbergHoffman.R418.Rayb.Supporting

/-!
# Assembly of the late-witness lemma, conditional on the planar lemmas

The statement of `ae_late_witnesses` follows from
the helper library of `LateAux`, the common direction set of a canonical family, the end
order of three canonical families, and the two contact lemmas of the proper-curve step
(the lower and the upper boundary), which are taken as exact premises.
-/

@[expose] public section

open MeasureTheory Filter Set

namespace AhlbergHoffman.A2.PartB.Late

open AhlbergHoffman AhlbergHoffman.A2

/-- The root-zero conclusion of the assembly, with sector confinement of the witnesses. -/
def LateZero (ω : Config) (FL FU : Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (C Pr : Config → Set (ℕ → ℤ × ℤ)) : Prop :=
  IsMetricConfig ω ∧ FL ω 0 ∈ rays ω 0 ∧ FU ω 0 ∈ rays ω 0 ∧
    (∀ g ∈ C ω, g ∈ rays ω (g 0)) ∧
    ∀ R M : ℕ,
      (∃ k ≥ M, ∃ g ∈ C ω, g ∈ Pr ω ∧ g 0 = FL ω 0 k ∧ EndsIcc (FL ω 0) (FU ω 0) g ∧
        (∀ i, (R : ℤ) < max |(g i).1| |(g i).2|) ∧ ∀ i, InSector (FL ω 0) (FU ω 0) (g i)) ∧
      ∃ k ≥ M, ∃ g ∈ C ω, g ∈ Pr ω ∧ g 0 = FU ω 0 k ∧ EndsIcc (FL ω 0) (FU ω 0) g ∧
        (∀ i, (R : ℤ) < max |(g i).1| |(g i).2|) ∧ ∀ i, InSector (FL ω 0) (FU ω 0) (g i)

theorem ae_late_zero_of_planar (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P)
    {q qU : Plane →L[ℝ] ℝ} (hqU : ∀ x : Plane, qU x = q (planeRot (planeRot (planeRot x))))
    {FL FU : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hL : IsCanonicalFamily P FL q)
    (hU : IsCanonicalFamily P FU qU)
    (C Pr : Config → Set (ℕ → ℤ × ℤ))
    (hCm : MeasurableSet {p : Config × (ℕ → ℤ × ℤ) | p.2 ∈ C p.1})
    (hPm : MeasurableSet {p : Config × (ℕ → ℤ × ℤ) | p.2 ∈ Pr p.1})
    (hCcov : ∀ᵐ ω ∂P, ∀ z (g : ℕ → ℤ × ℤ), g ∈ C (latticeShift z ω) ↔ (fun k => g k + z) ∈ C ω)
    (hPcov : ∀ᵐ ω ∂P, ∀ z (g : ℕ → ℤ × ℤ), g ∈ Pr (latticeShift z ω) ↔ (fun k => g k + z) ∈ Pr ω)
    (hCtail : ∀ᵐ ω ∂P, ∀ g ∈ C ω, ∀ i, (fun k => g (i + k)) ∈ C ω)
    (hCsect : ∀ᵐ ω ∂P, ∀ g ∈ C ω, g ∈ rays ω (g 0) ∧ EndsIcc (FL ω (g 0)) (FU ω (g 0)) g)
    (hPtail : ∀ᵐ ω ∂P, ∀ g g' : ℕ → ℤ × ℤ, g ∈ rays ω (g 0) → g' ∈ rays ω (g' 0) → Coalesce g g' →
      (g ∈ Pr ω ↔ g' ∈ Pr ω))
    (hpos : 0 < P {ω | ∃ g ∈ C ω, g 0 = 0 ∧ g ∈ Pr ω})
    (hA17 : ∀ (μ : PlaneNorm), IsShapeNorm P μ → ∀ {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
      {r : Plane →L[ℝ] ℝ}, IsCanonicalFamily P G r →
      ∃ K ⊆ contactArc μ r, IsCompact K ∧ IsConnected K ∧ ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, dir (G ω x) = K)
    (hA21 : ∀ {G₁ G₂ G₃ : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {r₁ r₂ r₃ : Plane →L[ℝ] ℝ},
      IsCanonicalFamily P G₁ r₁ → IsCanonicalFamily P G₂ r₂ → IsCanonicalFamily P G₃ r₃ →
      ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, EndsCCW (G₁ ω x) (G₂ ω x) (G₃ ω x) ↔ SlopeCCW r₁ r₂ r₃)
    (hlower : ∀ {ω : Config}, IsMetricConfig ω → ∀ {L U g : ℕ → ℤ × ℤ}, L ∈ rays ω 0 →
      U ∈ rays ω 0 → ¬ Coalesce L U → ∀ {v : ℤ × ℤ}, g ∈ rays ω v → EndsIcc L U g →
      ∀ (A : Plane ≃ₗᵢ[ℝ] Plane), LinearMap.det A.toLinearMap = 1 →
      (∀ u ∈ dir L, 0 ≤ (A u) 0 ∧ (A u) 1 ≤ 0) → (∀ u ∈ dir U, 0 ≤ (A u) 0 ∧ 0 ≤ (A u) 1) →
      dir U = planeRot '' dir L → (A (toPlane v)) 1 ≤ -10 →
      (∀ k, (A (toPlane (L k))) 0 ≤ (A (toPlane v)) 0 + 3 →
        3 < |(A (toPlane (L k))) 1 - (A (toPlane v)) 1|) →
      (∀ i, (A (toPlane (g i))) 0 ≤ 3 → 3 < |(A (toPlane (g i))) 1|) →
      ∃ i k, g i = L k ∧ ∀ j, i ≤ j → InSector L U (g j))
    (hupper : ∀ {ω : Config}, IsMetricConfig ω → ∀ {L U g : ℕ → ℤ × ℤ}, L ∈ rays ω 0 →
      U ∈ rays ω 0 → ¬ Coalesce L U → ∀ {v : ℤ × ℤ}, g ∈ rays ω v → EndsIcc L U g →
      ∀ (A : Plane ≃ₗᵢ[ℝ] Plane), LinearMap.det A.toLinearMap = 1 →
      (∀ u ∈ dir L, 0 ≤ (A u) 0 ∧ (A u) 1 ≤ 0) → (∀ u ∈ dir U, 0 ≤ (A u) 0 ∧ 0 ≤ (A u) 1) →
      dir U = planeRot '' dir L → 10 ≤ (A (toPlane v)) 1 →
      (∀ k, (A (toPlane (U k))) 0 ≤ (A (toPlane v)) 0 + 3 →
        3 < |(A (toPlane (U k))) 1 - (A (toPlane v)) 1|) →
      (∀ i, (A (toPlane (g i))) 0 ≤ 3 → 3 < |(A (toPlane (g i))) 1|) →
      ∃ i k, g i = U k ∧ ∀ j, i ≤ j → InSector L U (g j)) :
    ∀ᵐ ω ∂P, LateZero ω FL FU C Pr := by
  obtain ⟨μ, hμ, -, hsymm⟩ := exists_isShapeNorm_of_assumptionA2 P hP
  have hrotμ : ∀ x, μ.1 (planeRot x) = μ.1 x := fun x => (hsymm x).1
  have hsupp : IsSupporting μ q := by
    obtain ⟨-, hrays, -, -⟩ := hL.1
    have hne : (ae P).NeBot := ae_neBot.2 (IsProbabilityMeasure.ne_zero P)
    obtain ⟨ω, ⟨h, hω⟩, hr, hlin⟩ := (((R418.rayb_supporting_direction_ae P μ hμ).and
      (ae_isMetricConfig P hP)).and (hrays.and hL.2)).exists
    exact (h hω.1 (FL ω 0) q (hr 0).2 hlin).1
  have hq0 : q ≠ 0 := by
    obtain ⟨p, -, hp, -⟩ := hsupp
    intro h
    rw [h] at hp
    simp at hp
  obtain ⟨K, hKsub, hKc, hKconn, hK⟩ := hA17 μ hμ hL
  obtain ⟨A, hdet, hKq, hKr, hdich⟩ :=
    exists_frame_of_rotated_contact_sets μ hrotμ hsupp hKc hKconn hKsub
  have hKU := ae_dir_upper_eq P hP hA21 hq0 hqU hL hU hK
  have hnc := PartA.ae_not_coalesce_of_slopes_ne hL hU (ne_rot_slope hq0 hqU)
  have hSa : ∀ᵐ ω ∂P, Setup ω (FL ω) (FU ω) A := by
    filter_upwards [ae_isMetricConfig P hP, hL.1.2.1, hU.1.2.1, hL.1.2.2.2, hU.1.2.2.2, hnc, hK,
      hKU] with ω hω rL rU cL cU nc hK' hKU'
    exact ⟨hω, rL, rU, cL, cU, fun x => nc x x, hdet,
      fun x u hu => hKq u (by rw [← hK' x]; exact hu),
      fun x u hu => by
        rw [hKU' x] at hu
        exact hKr u hu,
      fun x => by rw [hKU' x, hK' x]⟩
  have hCa : ∀ᵐ ω ∂P, CovData ω FL FU C Pr := by
    filter_upwards [hL.1.2.2.1, hU.1.2.2.1, hCcov, hPcov, hCsect] with ω a b c d e
    exact ⟨fun z x => a x z, fun z x => b x z, c, d, e⟩
  have hBU0 : ∀ p, ((A.trans reflIso) p) 0 = (A p) 0 := fun p => reflIso_apply_zero (A p)
  have hBU1 : ∀ p, |((A.trans reflIso) p) 1| = |(A p) 1| := by
    intro p
    change |(reflIso (A p)) 1| = _
    rw [reflIso_apply_one, abs_neg]
  have hclaims : AeClaims P C Pr FL FU A (A.trans reflIso) := by
    rcases hdich with ⟨c, hc, hmargin⟩ | ⟨a, ha, hdiam, hKeq⟩
    · refine ae_claims_case1 P hP.ergodic C Pr hCm hPm hL.1 hU.1 hpos A (A.trans reflIso)
        (fun _ => rfl) (fun _ => rfl) hBU0 hBU1 (c := min c (1 / 2)) (lt_min hc (by norm_num))
        (min_le_right _ _) hSa hCa ?_ ?_
      · filter_upwards [hK] with ω h u hu
        rw [h 0] at hu
        have := hmargin u (Or.inl hu)
        have h2 : min c (1 / 2) * |(A u) 1| ≤ c * |(A u) 1| :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _)
        linarith
      · filter_upwards [hKU] with ω h u hu
        rw [h 0] at hu
        have := hmargin u (Or.inr hu)
        have h2 : min c (1 / 2) * |(A u) 1| ≤ c * |(A u) 1| :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _)
        linarith
    · exact ae_claims_case2 P hP.ergodic hμ C Pr hCm hPm hL.1 hU.1 hpos hdet hKeq hKr ha hdiam A
        (A.trans reflIso) (fun _ => rfl) (fun _ => rfl) hBU0 hBU1 hSa hCa
        (hK.mono fun ω h => h 0) (hKU.mono fun ω h => h 0)
  filter_upwards [hSa, hclaims, hCtail, hPtail, hCa] with ω hS hcl hct hpt hc
  refine ⟨hS.metric, hS.rayL 0, hS.rayU 0, fun g hg => (hc.sect g hg).1, fun R M => ?_⟩
  refine ⟨late_of_sources hct hpt hcl.1 (fun v g hg hs hv hΓ hP' =>
      hlower hS.metric (hS.rayL 0) (hS.rayU 0) (hS.noncoal 0) hg hs A hdet (hS.dirL 0) (hS.dirU 0)
        (hS.dirRot 0) hv hΓ hP') R M, late_of_sources hct hpt hcl.2 (fun v g hg hs hv hΓ hP' => ?_)
      R M⟩
  have hb0 : ∀ p, ((A.trans reflIso) p) 0 = (A p) 0 := hBU0
  have hb1 : ∀ p, ((A.trans reflIso) p) 1 = -(A p) 1 := fun p => reflIso_apply_one (A p)
  have habs : ∀ a b : ℝ, |-a - -b| = |a - b| := fun a b => by
    rw [show -a - -b = -(a - b) by ring, abs_neg]
  simp only [hb0, hb1, habs, abs_neg] at hv hΓ hP'
  exact hupper hS.metric (hS.rayL 0) (hS.rayU 0) (hS.noncoal 0) hg hs A hdet (hS.dirL 0)
    (hS.dirU 0) (hS.dirRot 0) (by linarith) hΓ hP'

theorem ae_late_witnesses_of_planar (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P)
    {q qU : Plane →L[ℝ] ℝ} (hqU : ∀ x : Plane, qU x = q (planeRot (planeRot (planeRot x))))
    {FL FU : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hL : IsCanonicalFamily P FL q)
    (hU : IsCanonicalFamily P FU qU)
    (C Pr : Config → Set (ℕ → ℤ × ℤ))
    (hCm : MeasurableSet {p : Config × (ℕ → ℤ × ℤ) | p.2 ∈ C p.1})
    (hPm : MeasurableSet {p : Config × (ℕ → ℤ × ℤ) | p.2 ∈ Pr p.1})
    (hCcov : ∀ᵐ ω ∂P, ∀ z (g : ℕ → ℤ × ℤ), g ∈ C (latticeShift z ω) ↔ (fun k => g k + z) ∈ C ω)
    (hPcov : ∀ᵐ ω ∂P, ∀ z (g : ℕ → ℤ × ℤ), g ∈ Pr (latticeShift z ω) ↔ (fun k => g k + z) ∈ Pr ω)
    (hCtail : ∀ᵐ ω ∂P, ∀ g ∈ C ω, ∀ i, (fun k => g (i + k)) ∈ C ω)
    (hCsect : ∀ᵐ ω ∂P, ∀ g ∈ C ω, g ∈ rays ω (g 0) ∧ EndsIcc (FL ω (g 0)) (FU ω (g 0)) g)
    (hPtail : ∀ᵐ ω ∂P, ∀ g g' : ℕ → ℤ × ℤ, g ∈ rays ω (g 0) → g' ∈ rays ω (g' 0) → Coalesce g g' →
      (g ∈ Pr ω ↔ g' ∈ Pr ω))
    (hpos : 0 < P {ω | ∃ g ∈ C ω, g 0 = 0 ∧ g ∈ Pr ω})
    (hA17 : ∀ (μ : PlaneNorm), IsShapeNorm P μ → ∀ {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
      {r : Plane →L[ℝ] ℝ}, IsCanonicalFamily P G r →
      ∃ K ⊆ contactArc μ r, IsCompact K ∧ IsConnected K ∧ ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, dir (G ω x) = K)
    (hA21 : ∀ {G₁ G₂ G₃ : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {r₁ r₂ r₃ : Plane →L[ℝ] ℝ},
      IsCanonicalFamily P G₁ r₁ → IsCanonicalFamily P G₂ r₂ → IsCanonicalFamily P G₃ r₃ →
      ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, EndsCCW (G₁ ω x) (G₂ ω x) (G₃ ω x) ↔ SlopeCCW r₁ r₂ r₃)
    (hlower : ∀ {ω : Config}, IsMetricConfig ω → ∀ {L U g : ℕ → ℤ × ℤ}, L ∈ rays ω 0 →
      U ∈ rays ω 0 → ¬ Coalesce L U → ∀ {v : ℤ × ℤ}, g ∈ rays ω v → EndsIcc L U g →
      ∀ (A : Plane ≃ₗᵢ[ℝ] Plane), LinearMap.det A.toLinearMap = 1 →
      (∀ u ∈ dir L, 0 ≤ (A u) 0 ∧ (A u) 1 ≤ 0) → (∀ u ∈ dir U, 0 ≤ (A u) 0 ∧ 0 ≤ (A u) 1) →
      dir U = planeRot '' dir L → (A (toPlane v)) 1 ≤ -10 →
      (∀ k, (A (toPlane (L k))) 0 ≤ (A (toPlane v)) 0 + 3 →
        3 < |(A (toPlane (L k))) 1 - (A (toPlane v)) 1|) →
      (∀ i, (A (toPlane (g i))) 0 ≤ 3 → 3 < |(A (toPlane (g i))) 1|) →
      ∃ i k, g i = L k ∧ ∀ j, i ≤ j → InSector L U (g j))
    (hupper : ∀ {ω : Config}, IsMetricConfig ω → ∀ {L U g : ℕ → ℤ × ℤ}, L ∈ rays ω 0 →
      U ∈ rays ω 0 → ¬ Coalesce L U → ∀ {v : ℤ × ℤ}, g ∈ rays ω v → EndsIcc L U g →
      ∀ (A : Plane ≃ₗᵢ[ℝ] Plane), LinearMap.det A.toLinearMap = 1 →
      (∀ u ∈ dir L, 0 ≤ (A u) 0 ∧ (A u) 1 ≤ 0) → (∀ u ∈ dir U, 0 ≤ (A u) 0 ∧ 0 ≤ (A u) 1) →
      dir U = planeRot '' dir L → 10 ≤ (A (toPlane v)) 1 →
      (∀ k, (A (toPlane (U k))) 0 ≤ (A (toPlane v)) 0 + 3 →
        3 < |(A (toPlane (U k))) 1 - (A (toPlane v)) 1|) →
      (∀ i, (A (toPlane (g i))) 0 ≤ 3 → 3 < |(A (toPlane (g i))) 1|) →
      ∃ i k, g i = U k ∧ ∀ j, i ≤ j → InSector L U (g j)) :
    ∀ᵐ ω ∂P, ∀ (x : ℤ × ℤ) (R M : ℕ),
      (∃ k ≥ M, ∃ g ∈ C ω, g ∈ Pr ω ∧ g 0 = FL ω x k ∧ EndsIcc (FL ω x) (FU ω x) g ∧
        ∀ i, (R : ℤ) < max |(g i).1| |(g i).2|) ∧
      ∃ k ≥ M, ∃ g ∈ C ω, g ∈ Pr ω ∧ g 0 = FU ω x k ∧ EndsIcc (FL ω x) (FU ω x) g ∧
        ∀ i, (R : ℤ) < max |(g i).1| |(g i).2| := by
  have hz := ae_late_zero_of_planar P hP hqU hL hU C Pr hCm hPm hCcov hPcov hCtail hCsect hPtail
    hpos hA17 hA21 hlower hupper
  refine ae_late_witnesses_of_zero P hL.1 hU.1 C Pr (hz.mono fun ω hω R M => ?_)
  obtain ⟨⟨k, hk, g, h1, h2, h3, h4, h5, -⟩, ⟨k', hk', g', h1', h2', h3', h4', h5', -⟩⟩ := hω.2.2.2.2 R M
  exact ⟨⟨k, hk, g, h1, h2, h3, h4, h5⟩, ⟨k', hk', g', h1', h2', h3', h4', h5'⟩⟩

end AhlbergHoffman.A2.PartB.Late
