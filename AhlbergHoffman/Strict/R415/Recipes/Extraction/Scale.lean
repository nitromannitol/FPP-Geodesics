/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Extraction.Numeric
import AhlbergHoffman.Strict.MI.AllPairs.Geometry
import AhlbergHoffman.Strict.Roads.Geometry
import Mathlib.Tactic

/-! # The extraction's choices and its scale conditions for large `n`

The order of choices is fixed with the plan; the numeric clauses of the extraction include
`cN ≤ j_n ≤ CN`.

* `ExtractionChoices`: the numbers and cones chosen with the face, the request and the
  plan (radii `K, H`, the cone `C₁ = Ub` and its gap `c₁`, the metric distance constant,
  the halo `θ, λ`, the row tolerances `δ, η, ε` with their column threshold `N₀`, the
  fine choices, the cone margin `κ'`, the site rounding `ρs`, and rates `A', V', R'`
  for the marked count, the row variation and the row size);
* `variationRate`, `badFineRate`, `rowSizeRate`: the rates of the row-variation bound, the bad
  fine count and the row-size bound; `rowVariationBound_eq` and `badFineBound_eq` write the
  first two bounds as their rate times `N` plus a remainder.

The strict rate inequalities between the choices and the plan (`NumericChoice.RateFacts`), the
scale hypotheses of the record of a template (`MetricScaleF`, `FineScaleF`, `ColumnScaleF`,
`ThinScaleF`, with `A = A'N`, `V = V'N`, `Rmax = R'N`, `d = 2` and the excess
`‖h‖ + B + ‖n x_n^⋆‖₁^α`), and the fact that all of them hold for every large `n` and every road
law with `β ≥ c₀` (`NumericChoice.eventually_scaleBounds`) are in the module
`Closure.Proofs.NumericChoice.ScaleGeneric`, for a general frame.

`SmallScale L X` says `X n ≤ εn^L` eventually for every `ε > 0`.
-/

@[expose] public noncomputable section

open Filter Topology Finset

namespace AhlbergHoffman.Strict.R415.Recipes.Extraction

open _root_.AhlbergHoffman.Strict.R415.Integrator

/-- `X = o(n^L)` from above. -/
def SmallScale (L : ℕ) (X : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, X n ≤ ε * ((n ^ L : ℕ) : ℝ)

namespace SmallScale

variable {L : ℕ} {X Y : ℕ → ℝ}

theorem add (hX : SmallScale L X) (hY : SmallScale L Y) : SmallScale L (fun n => X n + Y n) := by
  intro ε hε
  filter_upwards [hX (ε / 2) (half_pos hε), hY (ε / 2) (half_pos hε)] with n h1 h2
  linarith

theorem const_mul (hX : SmallScale L X) {Q : ℝ} (hQ : 0 ≤ Q) :
    SmallScale L (fun n => Q * X n) := by
  intro ε hε
  filter_upwards [hX (ε / (Q + 1)) (by positivity)] with n h
  have hN : 0 ≤ ((n ^ L : ℕ) : ℝ) := Nat.cast_nonneg _
  have hq : Q * (ε / (Q + 1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  calc Q * X n ≤ Q * (ε / (Q + 1) * ((n ^ L : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left h hQ
    _ = Q * (ε / (Q + 1)) * ((n ^ L : ℕ) : ℝ) := by ring
    _ ≤ ε * ((n ^ L : ℕ) : ℝ) := mul_le_mul_of_nonneg_right hq hN

theorem mono (hX : SmallScale L X) (h : ∀ᶠ n in atTop, Y n ≤ X n) : SmallScale L Y := by
  intro ε hε
  filter_upwards [hX ε hε, h] with n h1 h2
  linarith

end SmallScale

theorem smallScale_const {L : ℕ} (hL : 1 ≤ L) (C : ℝ) : SmallScale L (fun _ => C) :=
  fun _ hε => eventually_const_le_scale hL C hε

theorem smallScale_rpow {L : ℕ} {a : ℝ} (ha : a < L) : SmallScale L (fun n => (n : ℝ) ^ a) := by
  intro ε hε
  filter_upwards [eventually_le_scale (L := L) ha 1 hε] with n h
  linarith

theorem smallScale_natCast {L : ℕ} (hL : 2 ≤ L) : SmallScale L (fun n => (n : ℝ)) := by
  have h : (1 : ℝ) < L := by exact_mod_cast hL
  refine (smallScale_rpow h).mono (Eventually.of_forall fun n => ?_)
  rw [Real.rpow_one]

theorem smallScale_target_rpow (ep : Plane) {L : ℕ} {α : ℝ} (hα : 0 ≤ α)
    (hLα : ((L : ℝ) + 1) * α < L) :
    SmallScale L (fun n => latticeL1 (extractionTargetAt ep L n) ^ α) := by
  intro ε hε
  filter_upwards [eventually_target_rpow_le ep L hα hLα zero_le_one hε] with n h
  linarith

/-- `N = n^L` as a real number. -/
abbrev scaleN (L n : ℕ) : ℝ := ((n ^ L : ℕ) : ℝ)

/-- The extraction target of orientation `o` of a plan: `nearestVertex(nN e_o)` toward the
flat endpoint `e_o = (orientEnd f o)`. -/
abbrev target {μ : PlaneNorm} {f : FlatFace μ} (b : Plan f) (o : Fin 2) (n : ℕ) : ℤ × ℤ :=
  extractionTargetAt (orientEnd f o) b.lengthPower n

/-- The extraction's choices fixed with the face, the request and the plan. -/
structure ExtractionChoices where
  /-- the preliminary exit radius -/
  K : ℝ
  /-- the selected-cut radius `H_m` -/
  H : ℝ
  /-- the cone `C₁` of good piece displacements -/
  Ub : Set Plane
  /-- the off-cone deficit gap -/
  c₁ : ℝ
  /-- the distance constant of the metric event -/
  C₀ : ℝ
  /-- the rounding defect bound `|μ − h| ≤ B` at the target -/
  B : ℝ
  /-- the halo density -/
  θh : ℝ
  /-- the gauge tolerance `λ` -/
  lam : ℝ
  /-- the row tolerance -/
  δ : ℝ
  /-- the omission tolerance -/
  η : ℝ
  /-- the row error -/
  ε : ℝ
  /-- the column threshold of the row tolerances -/
  N₀ : ℕ
  /-- the fine cone -/
  Uf : Set Plane
  /-- the fine radius -/
  ϱ : ℝ
  /-- the fine cone slope -/
  κ : ℝ
  /-- the row band -/
  σ : ℝ
  /-- the hysteresis band -/
  bb : ℝ
  /-- the fine mass outside the fine cone -/
  εf : ℝ
  /-- the extreme-point modulus -/
  dmod : ℝ
  /-- the norm comparison `cμ ‖x‖ ≤ μ x` -/
  cμ : ℝ
  /-- the transverse slope on the fine cone -/
  εy : ℝ
  /-- the cone margin of `C₁` in `E`-coordinates -/
  κ' : ℝ
  /-- the site rounding radius -/
  ρs : ℝ
  /-- the rate of the marked count -/
  A' : ℝ
  /-- the rate of the row variation -/
  V' : ℝ
  /-- the rate of the row size -/
  R' : ℝ

/-- The rate of the row-variation bound. -/
def variationRate (φ : Plane ≃L[ℝ] (Fin 2 → ℝ)) (σ bb εy s cμ εf : ℝ) : ℝ :=
  (1 + σ / (bb - σ / 2)) * (εy + (s + 1) * ‖(φ : Plane →L[ℝ] (Fin 2 → ℝ))‖ / cμ * εf) / σ

/-- The rate of the bad fine count. -/
def badFineRate (φ : Plane ≃L[ℝ] (Fin 2 → ℝ)) (εf cμ ϱ : ℝ) : ℝ :=
  εf / (cμ * ϱ / ‖(φ : Plane →L[ℝ] (Fin 2 → ℝ))‖)

/-- The rate of the row-size bound. -/
def rowSizeRate (φ : Plane ≃L[ℝ] (Fin 2 → ℝ)) (s σ Klen la : ℝ) : ℝ :=
  (s + 1) * (Geometry.frameStepBound φ * (Klen * (la + 1))) / σ

section Scale

variable {μ : PlaneNorm} {f : FlatFace μ} (b : Plan f) (o : Fin 2) (ch : ExtractionChoices) (α Klen : ℝ)

end Scale

theorem rowVariationBound_eq (φ : Plane ≃L[ℝ] (Fin 2 → ℝ)) (σ bb εy N X e' Mb n s cμ εf : ℝ) :
    rowVariationBound φ σ bb εy (fineLengthBound N X e' Mb n) s cμ εf N =
      variationRate φ σ bb εy s cμ εf * N + (1 + σ / (bb - σ / 2)) * εy / σ * ((X + e' * Mb) / n) +
        (1 + σ / (bb - σ / 2)) * (σ / 2) / σ := by
  unfold rowVariationBound fineLengthBound variationRate; ring

theorem badFineBound_eq (φ : Plane ≃L[ℝ] (Fin 2 → ℝ)) (εf N cμ ϱ : ℝ) :
    badFineBound φ εf N cμ ϱ = badFineRate φ εf cμ ϱ * N + 1 := by
  unfold badFineBound badFineRate; ring

section Eventually

variable {μ : PlaneNorm} {f : FlatFace μ} {b : Plan f} {o : Fin 2} {ch : ExtractionChoices}
  {α Klen : ℝ}

end Eventually

end AhlbergHoffman.Strict.R415.Recipes.Extraction
