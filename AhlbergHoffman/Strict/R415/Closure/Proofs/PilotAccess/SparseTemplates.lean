/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Defs.LocalizedAccess
public import AhlbergHoffman.Strict.R415.Integrator.ColumnLocality
public import AhlbergHoffman.Strict.R415.Recipes.Access.Sparse
import Mathlib.Tactic

/-! # Compatible phase templates on a sparse residue class

The phase keys of a test at a site are the canonical walls of the access world in the `2R + 1`
columns around the site's first coordinate. On a sparse residue class with spacing at least
`2R + 1`, two sites either have the same column window (same first coordinate) or disjoint ones, and
the offset of a column inside its window is its residue modulo the spacing. So one global phase
assignment, reading each wall's column off its phase key (`Gauges.cell_phaseKey_wallCopy`), gives every
site the prescribed pattern (`compatible_templates`).
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess

open AhlbergHoffman.Strict.R415.Integrator AhlbergHoffman.Strict.R415.Recipes
  AhlbergHoffman.Strict.R415.Recipes.Access AhlbergHoffman.Strict.R415.Closure

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

theorem siteCoord_sparseSite (Sp : ℕ+) (v : Fin 2 → Fin (Sp : ℕ)) (w : Site) (i : Fin 2) :
    siteCoord (sparseSite Sp v w) i = ((v i : ℕ) : ℤ) + (Sp : ℤ) * siteCoord w i := by
  have h := siteCoord_siteOfInt (fun j => ((v j : ℕ) : ℤ)) i
  simp only [sparseSite, siteCoord, map_add, map_zsmul, Finsupp.coe_add, Finsupp.coe_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h ⊢
  rw [show siteBasis.repr (residueSite Sp v) i = ((v i : ℕ) : ℤ) from h]

/-- **Compatible templates.** On a sparse residue class with spacing at least `2R + 1`, one
global phase assignment realizes a prescribed pattern on the phase keys of every site. -/
theorem compatible_templates (I : Run P p S) (o : Fin 2) (R : ℕ) (Sp : ℕ+)
    (hSp : 2 * R + 1 ≤ (Sp : ℕ)) (v : Fin 2 → Fin (Sp : ℕ))
    (ν : Fin (2 * R + 1) → Fin (I.plan.phaseSize : ℕ)) :
    ∃ π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ), ∀ (w : Site) (i : Fin (2 * R + 1)),
      π (RealizedAccess.keys I o R (siteVec (sparseSite Sp v w)) i) = ν i := by
  let r₀ : ℤ := ((v 0 : ℕ) : ℤ) - R
  let col : WorldKey × (ℤ × ℤ) → ℤ := fun k =>
    (Gauges.cell I (RealizedAccess.world o) ⟨0, I.plan.phaseSize.pos⟩ (phaseCoord I k)).1
  refine ⟨fun k => if h : ((col k - r₀) % (Sp : ℤ)).toNat < 2 * R + 1 then ν ⟨_, h⟩
    else ⟨0, I.plan.phaseSize.pos⟩, fun w i => ?_⟩
  have hc : col (RealizedAccess.keys I o R (siteVec (sparseSite Sp v w)) i) =
      siteCoord (sparseSite Sp v w) 0 + (i : ℕ) - R :=
    Gauges.cell_phaseKey_wallCopy I WorldKind.primary o _
  have hSp' : (0 : ℤ) < (Sp : ℤ) := by exact_mod_cast Sp.pos
  have hi : ((i : ℕ) : ℤ) < (Sp : ℤ) := by
    have := i.isLt
    omega
  have hmod : (col (RealizedAccess.keys I o R (siteVec (sparseSite Sp v w)) i) - r₀) % (Sp : ℤ) =
      (i : ℕ) := by
    rw [hc, siteCoord_sparseSite]
    rw [show ((v 0 : ℕ) : ℤ) + (Sp : ℤ) * siteCoord w 0 + ((i : ℕ) : ℤ) - (R : ℤ) - r₀ =
        ((i : ℕ) : ℤ) + (Sp : ℤ) * siteCoord w 0 by simp only [r₀]; ring]
    rw [Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt (by positivity) hi
  have hlt : ((col (RealizedAccess.keys I o R (siteVec (sparseSite Sp v w)) i) - r₀) %
      (Sp : ℤ)).toNat < 2 * R + 1 := by
    rw [hmod, Int.toNat_natCast]
    exact i.isLt
  simp only [dite_eq_left hlt]
  congr 1
  apply Fin.ext
  simp only [hmod, Int.toNat_natCast]

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess
