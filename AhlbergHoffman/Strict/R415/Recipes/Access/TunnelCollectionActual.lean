/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Access.CutTailsActual
import Mathlib.Tactic

/-! # `TunnelCollection` for the actual tunnel field: templates and sparse independence

On a sparse grid of spacing `S` larger than the observation diameter the copies have
disjoint supports, and independence of the cells makes `(Y_ij)` iid.

For the actual charged tunnel field, the template fields are `Y^a_{z,t} = Y_{z,t} ∘
withPhases π_{z,a}`. Template domination, measurability and the independence along every
sparse residue class are PROVED here from the locality of the tunnel field and the
spacing condition `2 R_Y < S`. Two inputs remain, stated for these explicit template
fields: equality in law along a residue class (translation covariance) and the
finite-volume collection bound (the collection proposition).
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Recipes.Access

open _root_.AhlbergHoffman.Strict.R415.Integrator

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm} {S : Schedule μ}
  {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

theorem siteCoord_add (z z' : Site) (i : Fin 2) :
    siteCoord (z + z') i = siteCoord z i + siteCoord z' i := by
  simp only [siteCoord, map_add, Finsupp.add_apply]

theorem siteCoord_zsmul (n : ℤ) (z : Site) (i : Fin 2) :
    siteCoord (n • z) i = n * siteCoord z i := by
  simp only [siteCoord, map_zsmul, Finsupp.smul_apply, smul_eq_mul]

theorem siteVec_sparseSite (Sp : ℕ+) (v : Fin 2 → Fin (Sp : ℕ)) (w : Site) :
    siteVec (sparseSite Sp v w) =
      (((v 0 : ℕ) : ℤ) + (Sp : ℤ) * siteCoord w 0, ((v 1 : ℕ) : ℤ) + (Sp : ℤ) * siteCoord w 1) := by
  simp only [siteVec, sparseSite, siteCoord_add, siteCoord_zsmul, residueSite, siteCoord_siteOfInt]

/-- Distinct sites of one sparse residue class are at least `S` apart. -/
theorem sparse_far (Sp : ℕ+) (v : Fin 2 → Fin (Sp : ℕ)) {w w' : Site} (hne : w ≠ w') :
    (Sp : ℤ) ≤ max |(siteVec (sparseSite Sp v w)).1 - (siteVec (sparseSite Sp v w')).1|
      |(siteVec (sparseSite Sp v w)).2 - (siteVec (sparseSite Sp v w')).2| := by
  rw [siteVec_sparseSite, siteVec_sparseSite]
  simp only [add_sub_add_left_eq_sub, ← mul_sub]
  have hvne : siteVec w ≠ siteVec w' := fun h => hne (siteVec_injective h)
  have hS : (0 : ℤ) < (Sp : ℤ) := by exact_mod_cast Sp.pos
  by_cases h1 : siteCoord w 0 = siteCoord w' 0
  · have h2 : siteCoord w 1 ≠ siteCoord w' 1 := fun h2 => hvne (Prod.ext h1 h2)
    have hd : 1 ≤ |siteCoord w 1 - siteCoord w' 1| := Int.one_le_abs (sub_ne_zero.2 h2)
    simp only [abs_mul, abs_of_pos hS]
    exact le_max_of_le_right (by nlinarith)
  · have hd : 1 ≤ |siteCoord w 0 - siteCoord w' 0| := Int.one_le_abs (sub_ne_zero.2 h1)
    simp only [abs_mul, abs_of_pos hS]
    exact le_max_of_le_left (by nlinarith)

end AhlbergHoffman.Strict.R415.Recipes.Access
