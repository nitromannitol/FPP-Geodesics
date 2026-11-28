/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.OneCornerCrossing.CrossingMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Positive crossing velocities

The positive mean velocity gives positive measure;
uniqueness of velocity and almost sure inversion give invariance in both directions.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux PartB.CornerFlux.Contour OneCorner
namespace OneCornerCrossingAux

theorem velocity_unique {A : Config → Vertex → ℝ} {ξ : State} {v w : Plane}
    (hv : HasVelocity A ξ v) (hw : HasVelocity A ξ w) : v = w :=
  tendsto_nhds_unique hv.1.1 hw.1.1

theorem plusSet_ae_velocity {P : Measure Config} {A : Config → Vertex → ℝ}
    (hA : ∀ x, AEMeasurable (fun ω => A ω x) P) {V : State → Plane}
    (hv : ∀ᵐ ξ ∂crossMeasure A P, HasVelocity A ξ (V ξ)) (u : Plane) :
    ∀ᵐ ξ ∂crossMeasure A P, ξ ∈ plusSet A u ↔ 0 < inner ℝ (V ξ) u := by
  filter_upwards [ae_mem_crossSet hA, hv] with ξ hξ hvel
  constructor
  · rintro ⟨-, w, hw, hpos⟩
    rwa [velocity_unique hvel hw]
  · exact fun h => ⟨hξ, V ξ, hvel, h⟩

theorem corner_direction_ne_zero {μ : PlaneNorm} {p u : Plane}
    (hu : IsCornerDir μ p u) : u ≠ 0 := by
  have hp : p ≠ 0 := by
    intro h
    have hz := hu.1.1
    rw [h, map_zero] at hz
    exact zero_ne_one hz
  rw [hu.2]
  exact smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hp)) hp

theorem slope_ne_of_ccw {a r₁ r₂ : Slope} (h : SlopeCCW a r₁ r₂) : r₂ ≠ r₁ := by
  intro he
  rw [he] at h
  rcases h.2.2.2 with h | h | h <;> linarith only [h.1, h.2]

end OneCornerCrossingAux

theorem Route.F114 (hF106 : Stmt.F106) (hF107 : Stmt.F107)
    (hF112 : Stmt.F112) : Stmt.F114 := by
  intro P _ hP μ hμ C hC p u hu a b r₁ r₂ ha hb hr₁ hr₂ hord
  obtain ⟨V, -, hVint, hVvel, hVS, hVflux⟩ :=
    hF112 P hP hμ hC hu ha hb hr₁ hr₂ hord
  have hmem := OneCornerCrossingAux.plusSet_ae_velocity
    (OneCornerCrossingAux.aemeasurable_level_coordinate hC hr₁.1 hr₂.1) hVvel u
  have hS := (hF107 P hP hC hr₁.1 hr₂.1).1
  have hR := (hF107 P hP hC hr₁.1 hr₂.1).2
  have hpullS {Q : State → Prop} (h : ∀ᵐ ξ ∂crossMeasure (level C r₁ r₂) P, Q ξ) :
      ∀ᵐ ξ ∂crossMeasure (level C r₁ r₂) P, Q (crossStep (level C r₁ r₂) ξ) :=
    ae_of_ae_map hS.1 (hS.2.symm ▸ h)
  have hpullR {Q : State → Prop} (h : ∀ᵐ ξ ∂crossMeasure (level C r₁ r₂) P, Q ξ) :
      ∀ᵐ ξ ∂crossMeasure (level C r₁ r₂) P, Q (crossBack (level C r₁ r₂) ξ) :=
    ae_of_ae_map hR.1 (hR.2.symm ▸ h)
  refine ⟨?_, ?_⟩
  · have hu0 := OneCornerCrossingAux.corner_direction_ne_zero hu
    have hba := sub_ne_zero.mpr (OneCornerCrossingAux.slope_ne_of_ccw hord.1)
    have hint : ∫ ξ, inner ℝ u (V ξ) ∂crossMeasure (level C r₁ r₂) P =
        ‖r₂ - r₁‖ * ‖u‖ ^ 2 := by
      rw [integral_inner hVint u, hVflux, inner_smul_right, real_inner_self_eq_norm_sq]
    have hpos : 0 < ‖r₂ - r₁‖ * ‖u‖ ^ 2 :=
      mul_pos (norm_pos_iff.mpr hba) (pow_pos (norm_pos_iff.mpr hu0) 2)
    by_contra hn
    have hz : crossMeasure (level C r₁ r₂) P (plusSet (level C r₁ r₂) u) = 0 :=
      le_antisymm (not_lt.mp hn) bot_le
    have hae : ∀ᵐ ξ ∂crossMeasure (level C r₁ r₂) P, ξ ∉ plusSet (level C r₁ r₂) u := by
      rw [ae_iff]
      simpa using hz
    have hnonpos : ∫ ξ, inner ℝ u (V ξ) ∂crossMeasure (level C r₁ r₂) P ≤ 0 := by
      apply integral_nonpos_of_ae
      filter_upwards [hae, hmem] with ξ hn hm
      rw [real_inner_comm]
      exact not_lt.mp (fun h => hn (hm.mpr h))
    linarith only [hint, hpos, hnonpos]
  · filter_upwards [hmem, hpullS hmem, hpullR hmem, hVS, hpullR hVS,
      hF106 P hP hC hr₁.1 hr₂.1] with ξ h0 h1 h2 h3 h4 h5
    have hvback : V (crossBack (level C r₁ r₂) ξ) = V ξ := by
      rw [h5.2] at h4
      exact h4.symm
    exact ⟨by rw [h1, h3, h0], by rw [h2, hvback, h0]⟩

end AhlbergHoffman.A2.PartF
