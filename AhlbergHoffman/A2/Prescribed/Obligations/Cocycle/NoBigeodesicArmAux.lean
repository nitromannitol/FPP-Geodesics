/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core
public import AhlbergHoffman.A2.Faces.Core.Calibration
public import AhlbergHoffman.A2.PartA.Obligations.RayBasics
public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.R418.Sector.Bigeodesic
public import AhlbergHoffman.R418.Rayb.Supporting
public import AhlbergHoffman.R418.Rayb.Cocycle

/-!
# No bigeodesic arm in an end with finite ancestor sets: helpers

Pathwise facts for the last assertion of `lem:compactness` (Part II, Lemma 2.3 and Section 2).
If the forward arm of a bigeodesic `g` from `g i` coalesces with the representative `H (g i)`, the Busemann
function of the end is the Busemann function of every shifted forward arm of `g`, so every step
`g m → g (m + 1)` is tight and is the first step of `H (g m)`. Then every `g m` with `m ≤ i` is an
ancestor of `g i`, and the injectivity of `g` contradicts finiteness of the ancestor set. The backward
arm is the forward arm of the reversed bigeodesic.
-/

public section

open Filter Set

namespace AhlbergHoffman.A2.Prescribed

/-- Coalescence is symmetric. -/
theorem noBigeoArm_coalesce_symm {f g : ℕ → ℤ × ℤ} (h : Coalesce f g) : Coalesce g f := by
  obtain ⟨i, j, hij⟩ := h
  exact ⟨j, i, fun k => (hij k).symm⟩

/-- Coalescence for the `A2` surface definition gives coalescence in the `R418` library sense. -/
theorem noBigeoArm_coalesce_r418 {f g : ℕ → ℤ × ℤ} (h : Coalesce f g) : R418.Coalesce f g := by
  obtain ⟨i, j, hij⟩ := h
  exact ⟨i, j, hij⟩

/-- Two forward arms of one `ℤ`-indexed path coalesce. -/
theorem noBigeoArm_coalesce_shift (g : ℤ → ℤ × ℤ) (m m' : ℤ) :
    Coalesce (fun k : ℕ => g (m + k)) (fun k : ℕ => g (m' + k)) := by
  refine ⟨(m' - m).toNat, (m - m').toNat, fun k => ?_⟩
  have : m + (((m' - m).toNat + k : ℕ) : ℤ) = m' + (((m - m').toNat + k : ℕ) : ℤ) := by
    push_cast; omega
  exact congrArg g this

/-- The first step of a geodesic ray is a tight successor for any Busemann function of the ray. -/
theorem noBigeoArm_isTightSuccessor_zero {ω : Config} {r : ℕ → ℤ × ℤ} (hr : IsRay ω r)
    {B : ℤ × ℤ → ℤ × ℤ → ℝ} (hB : IsBusemann ω r B) : IsTightSuccessor ω B (r 0) (r 1) := by
  obtain ⟨hadj, hgeo⟩ := hr
  refine ⟨hadj 0, ?_⟩
  have hcal := R418.isBusemann_calibration hB ⟨hadj, hgeo⟩ (Nat.zero_le 1)
  rw [hcal]
  have h := hgeo 0 1
  unfold IsGeodesic at h
  have h2 := R418.Exist.walkCost_raySegment ω r hadj 0 1
  simp at h2
  have : (passageTime ω (r 0) (r 1) : ℝ) = (walkCost ω (raySegment r hadj 0 1) : ℝ) := by
    simpa using congrArg (fun x : NNReal => (x : ℝ)) h.symm
  rw [this, h2]

/-- A bigeodesic on a metric configuration whose forward arm from `g i` coalesces with `H (g i)`, for an
end `H` with finite ancestor sets, does not exist. -/
theorem noBigeoArm_not_coalesce_forward {ω : Config} (hω : IsMetricConfig ω)
    {H : ℤ × ℤ → ℕ → ℤ × ℤ} (hH : IsRepresentedEnd ω H)
    (hfin : ∀ y : ℤ × ℤ, (ancestors H y).Finite) {g : ℤ → ℤ × ℤ} (hg : IsBigeodesic ω g) (i : ℤ) :
    ¬ Coalesce (fun k : ℕ => g (i + k)) (H (g i)) := by
  intro hc
  obtain ⟨B, hB⟩ := R418.exists_isBusemann ω (hH.isRay 0)
  obtain ⟨-, htail, htight⟩ :=
    AhlbergHoffman.A2.PartA.coalescing_family_busemann hω hH.1 hH.2 hB
  have hstep : ∀ m : ℤ, H (g m) 1 = g (m + 1) := by
    intro m
    have hB1 := R418.IsBusemann.of_coalesce hB (noBigeoArm_coalesce_r418 (hH.coalesce 0 (g i)))
    have hB2 := R418.IsBusemann.of_coalesce hB1 (noBigeoArm_coalesce_r418 (noBigeoArm_coalesce_symm hc))
    have hB3 := R418.IsBusemann.of_coalesce hB2 (noBigeoArm_coalesce_r418 (noBigeoArm_coalesce_shift g i m))
    have := noBigeoArm_isTightSuccessor_zero (hg m) hB3
    simp only [Nat.cast_zero, add_zero, Nat.cast_one] at this
    exact ((htight _ _).mp this).symm
  have hall : ∀ n : ℕ, ∀ m : ℤ, H (g m) n = g (m + n) := by
    intro n
    induction n with
    | zero => intro m; simpa using hH.apply_zero (g m)
    | succ n ih =>
      intro m
      have := htail (g m) 1 n
      rw [hstep m, ih (m + 1)] at this
      rw [show 1 + n = n + 1 by omega] at this
      rw [← this]; congr 1; push_cast; ring
  have hinj : Function.Injective g := (Glue.isLine_planar hω.1 hg).injective
  have hsub : g '' Iic i ⊆ ancestors H (g i) := by
    rintro _ ⟨m, hm, rfl⟩
    exact ⟨(i - m).toNat, by rw [hall]; congr 1; simp at hm; omega⟩
  have hfin' : (g '' Iic i).Finite := (hfin (g i)).subset hsub
  exact Set.not_infinite.mpr ((Set.finite_image_iff hinj.injOn).mp hfin') (Set.Iic_infinite i)

/-- The backward arm of a bigeodesic is the forward arm of the reversed bigeodesic. -/
theorem noBigeoArm_not_coalesce_backward {ω : Config} (hω : IsMetricConfig ω)
    {H : ℤ × ℤ → ℕ → ℤ × ℤ} (hH : IsRepresentedEnd ω H)
    (hfin : ∀ y : ℤ × ℤ, (ancestors H y).Finite) {g : ℤ → ℤ × ℤ} (hg : IsBigeodesic ω g) (i : ℤ) :
    ¬ Coalesce (fun k : ℕ => g (i - k)) (H (g i)) := by
  intro hc
  refine noBigeoArm_not_coalesce_forward hω hH hfin (R418.Sector.isBigeodesic_neg hg) (-i) ?_
  have e : ∀ k : ℕ, -(-i + (k : ℤ)) = i - k := fun k => by ring
  simpa only [e, neg_neg] using hc

end AhlbergHoffman.A2.Prescribed
