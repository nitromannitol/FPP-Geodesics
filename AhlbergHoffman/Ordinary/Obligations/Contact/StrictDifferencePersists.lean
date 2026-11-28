/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.AssumptionA1
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.BiDir
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Ordinary.Core.Law
public import AhlbergHoffman.Ordinary.Core.Terminal
public import AhlbergHoffman.Ordinary.Core.Excess
import AhlbergHoffman.Ordinary.Obligations.Contact.CalibratedRay
import AhlbergHoffman.Ordinary.Obligations.Contact.StrictDifferencePersistsAuxGeometry

/-!
# A strict difference persists to high rows

Source: Part I, Section 8 (a strict difference persists to every sufficiently high row; pathwise, also at a sample-selected coefficient).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **A strict difference persists to high rows** (Part I, Section 8). Under the broader law, almost surely the
following holds for every supporting form `f` all of whose contacts lie in the open upper half-plane: if two ordinary
limits `Pl`, `Ql` at the contact of `f` differ at some pair of sites, then on every sufficiently high row there are
two sites `a`, `b` at which they differ. -/
theorem ae_exists_rowPair_ne_of_contactLimit_ne (P : Measure Config) [IsProbabilityMeasure P] (hP : BroaderLaw P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) :
    ∀ᵐ ω ∂P, ∀ f : Plane →L[ℝ] ℝ, IsSupporting μ f → (∀ u ∈ contactArc μ f, 0 < u 1) →
      ∀ Pl Ql : ℤ × ℤ → ℤ × ℤ → ℝ, IsContactLimit ω (contactArc μ f) Pl →
        IsContactLimit ω (contactArc μ f) Ql → ∀ x y : ℤ × ℤ, Pl x y ≠ Ql x y →
          ∀ᶠ n : ℤ in atTop, ∃ a b : ℤ × ℤ, a.2 = n ∧ b.2 = n ∧ Pl a b ≠ Ql a b := by
  filter_upwards [ae_exists_calibratedRay P hP μ hμ] with ω hω
  intro f hf hpos Pl Ql hPl hQl x y hxy
  have hK := StrictDifferencePersistsAux.isCompact_contactArc μ f
  have hder : ∀ u ∈ contactArc μ f, ‖u‖ = 1 ∧ HasFDerivAt (⇑μ.1) f u := fun u hu =>
    ⟨hu.1, StrictDifferencePersistsAux.hasFDerivAt_of_mem_contactArc P hP μ hμ f hf hu⟩
  -- the ordered case: `h = (Pl - Ql)(x, ·)` is larger at `s` than at `t`
  have key : ∀ s t : ℤ × ℤ, Pl x t - Ql x t < Pl x s - Ql x s →
      ∀ᶠ n : ℤ in atTop, ∃ a b : ℤ × ℤ, a.2 = n ∧ b.2 = n ∧ Pl a b ≠ Ql a b := by
    intro s t hst
    obtain ⟨p, ⟨hp0, hpadj, -⟩, hpinj, hpdir, -, -, hp81⟩ := hω _ f hK hder Pl hPl s
    obtain ⟨q, ⟨hq0, hqadj, -⟩, hqinj, hqdir, -, -, hq81⟩ := hω _ f hK hder Ql hQl t
    have hrow : ∀ g : ℕ → ℤ × ℤ, Function.Injective g → dir g ⊆ contactArc μ f →
        Tendsto (fun i => (g i).2) atTop atTop := fun g hg hd => by
      refine StrictDifferencePersistsAux.tendsto_snd_atTop_of_dir_subset ?_ hK hpos hd
      have := hg.tendsto_cofinite
      rwa [Nat.cofinite_eq_atTop] at this
    have hpup := hrow p hpinj hpdir
    have hqup := hrow q hqinj hqdir
    filter_upwards [eventually_ge_atTop (max s.2 t.2)] with n hn
    obtain ⟨i, hi⟩ := StrictDifferencePersistsAux.exists_row_eq hpadj (n := n)
      (by rw [hp0]; exact (le_max_left _ _).trans hn) hpup
    obtain ⟨j, hj⟩ := StrictDifferencePersistsAux.exists_row_eq hqadj (n := n)
      (by rw [hq0]; exact (le_max_right _ _).trans hn) hqup
    refine ⟨q j, p i, hj, hi, fun heq => ?_⟩
    have h1 := hp81 _ Ql hQl x i
    have h2 := hq81 _ Pl hPl x j
    have h3 := hPl.add x (q j) (p i)
    have h4 := hQl.add x (q j) (p i)
    linarith
  have hx := hPl.self x
  have hx' := hQl.self x
  rcases lt_or_gt_of_ne (sub_ne_zero.2 hxy) with h | h
  · refine key x y ?_
    have h1 : Pl x y - Ql x y < 0 := h
    linarith
  · refine key y x ?_
    have h1 : 0 < Pl x y - Ql x y := h
    linarith

end AhlbergHoffman.Ordinary
