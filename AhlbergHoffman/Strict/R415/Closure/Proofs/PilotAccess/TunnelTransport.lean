/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess.RewardGeometry
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotReplacement.GraphShift
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotGeometry.LinkColumn
import Mathlib.Tactic

/-! # Tunnel classes along index shifts

If two roads correspond on a clock window up to an index shift (window membership, walk points and raw
costs, `RoadTransport`), every admissible tunnel path of the first pair is carried to one of the second
pair by shifting its attachments (`transportPath`), with the same center-label cost when the
centers shift too, the center gauges agree, and the weights agree on the path's edges
(`centerLabelCost_transport`). The transport is symmetric, so the tunnel infima agree
(`tunnelInfimum_eq_of_transport`).
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess

open AhlbergHoffman.Strict.R415.Recipes AhlbergHoffman.Strict.R415.Recipes.Access

/-- Two roads correspond on the clock window `[a, b]` up to the index shift `d`. -/
structure RoadTransport (h : Plane →L[ℝ] ℝ) (env env' : Config) (R R' : ParametrizedWalk)
    (a b : ℝ) (d : ℤ) : Prop where
  mem : ∀ u, R'.1.2 u ∈ Icc a b ↔ R.1.2 (u - d) ∈ Icc a b
  point : ∀ u, R.1.2 u ∈ Icc a b → walkPoint R' (u + d) = walkPoint R u
  raw : ∀ u t, R.1.2 u ∈ Icc a b → R.1.2 t ∈ Icc a b →
    P2.rawOccurrenceCost h env' R' (u + d) (t + d) = P2.rawOccurrenceCost h env R u t

variable {h : Plane →L[ℝ] ℝ} {env env' : Config} {Rm Rp Rm' Rp' : ParametrizedWalk}
  {a b c d : ℝ} {dm dp : ℤ} {D : Set Plane}

theorem RoadTransport.mem_shift {R R' : ParametrizedWalk} {d : ℤ}
    (hT : RoadTransport h env env' R R' a b d) (u : ℝ) :
    R'.1.2 (u + d) ∈ Icc a b ↔ R.1.2 u ∈ Icc a b := by
  have h' := hT.mem (u + d)
  rwa [add_sub_cancel_right] at h'

theorem RoadTransport.symm {R R' : ParametrizedWalk} {d : ℤ}
    (hT : RoadTransport h env env' R R' a b d) : RoadTransport h env' env R' R a b (-d) where
  mem u := by
    have h' := hT.mem_shift u
    push_cast
    rw [sub_neg_eq_add]
    exact h'.symm
  point u hu := by
    have hu' : R.1.2 (u - d) ∈ Icc a b := (hT.mem u).mp hu
    have h' := hT.point _ hu'
    push_cast
    rw [sub_add_cancel] at h'
    rw [← sub_eq_add_neg]
    exact h'.symm
  raw u t hu ht := by
    have hu' : R.1.2 (u - d) ∈ Icc a b := (hT.mem u).mp hu
    have ht' : R.1.2 (t - d) ∈ Icc a b := (hT.mem t).mp ht
    have h' := hT.raw _ _ hu' ht'
    push_cast
    rw [sub_add_cancel, sub_add_cancel] at h'
    rw [← sub_eq_add_neg, ← sub_eq_add_neg]
    exact h'.symm

theorem exists_get_of_eq {α : Type*} {l l' : List α} (hl : l' = l) (i : Fin l'.length) :
    ∃ j : Fin l.length, l'.get i = l.get j := by
  subst hl
  exact ⟨i, rfl⟩

/-- **The transport of a tunnel path.** -/
def transportPath (hm : RoadTransport h env env' Rm Rm' a b dm)
    (hp : RoadTransport h env env' Rp Rp' c d dp) (q : TunnelPath Rm Rp a b c d D) :
    TunnelPath Rm' Rp' a b c d D where
  leftOccurrence := q.leftOccurrence + dm
  rightOccurrence := q.rightOccurrence + dp
  left_mem := (hm.mem_shift _).mpr q.left_mem
  right_mem := (hp.mem_shift _).mpr q.right_mem
  path := PilotReplacement.copyWalk q.path
    (Subtype.ext (hm.point _ q.left_mem).symm) (Subtype.ext (hp.point _ q.right_mem).symm)
  left_in := by
    rw [hm.point _ q.left_mem]
    exact q.left_in
  right_in := by
    rw [hp.point _ q.right_mem]
    exact q.right_in
  contained i θ := by
    obtain ⟨j, hj⟩ := exists_get_of_eq (PilotReplacement.segments_copy q.path _ _) i
    rw [hj]
    exact q.contained j θ

theorem centerLabelCost_transport (hm : RoadTransport h env env' Rm Rm' a b dm)
    (hp : RoadTransport h env env' Rp Rp' c d dp) (gm gp u₀ v₀ : ℝ) (hu₀ : Rm.1.2 u₀ ∈ Icc a b)
    (hv₀ : Rp.1.2 v₀ ∈ Icc c d) (q : TunnelPath Rm Rp a b c d D)
    (henv : ∀ e ∈ Closure.crossingEdges q.path, env' e = env e) :
    centerLabelCost h env' Rm' Rp' gm gp (u₀ + dm) (v₀ + dp) (transportPath hm hp q) =
      centerLabelCost h env Rm Rp gm gp u₀ v₀ q := by
  have hc : (metricGraphWalkCost env' (transportPath hm hp q).path : ℝ) =
      metricGraphWalkCost env q.path := by
    have h1 := PilotReplacement.walkCost_copy env' q.path
      (x' := Roads.walkPointGraph Rm' (q.leftOccurrence + dm))
      (y' := Roads.walkPointGraph Rp' (q.rightOccurrence + dp))
      (Subtype.ext (hm.point _ q.left_mem).symm) (Subtype.ext (hp.point _ q.right_mem).symm)
    have h2 := PilotGeometry.metricGraphWalkCost_congr q.path henv
    exact_mod_cast h1.trans h2
  unfold centerLabelCost
  rw [hc]
  simp only [transportPath]
  rw [hm.raw _ _ hu₀ q.left_mem, hp.raw _ _ q.right_mem hv₀, hm.point _ q.left_mem,
    hp.point _ q.right_mem]

theorem tunnelInfimum_le_of_transport (hm : RoadTransport h env env' Rm Rm' a b dm)
    (hp : RoadTransport h env env' Rp Rp' c d dp) (gm gp u₀ v₀ : ℝ) (hu₀ : Rm.1.2 u₀ ∈ Icc a b)
    (hv₀ : Rp.1.2 v₀ ∈ Icc c d)
    (henv : ∀ q : TunnelPath Rm Rp a b c d D, ∀ e ∈ Closure.crossingEdges q.path, env' e = env e) :
    tunnelInfimum h env' Rm' Rp' gm gp (u₀ + dm) (v₀ + dp) a b c d D ≤
      tunnelInfimum h env Rm Rp gm gp u₀ v₀ a b c d D := by
  refine le_iInf fun q => ?_
  rw [← centerLabelCost_transport hm hp gm gp u₀ v₀ hu₀ hv₀ q (henv q)]
  exact tunnelInfimum_le h env' Rm' Rp' gm gp _ _ (transportPath hm hp q)

/-- **Tunnel infima along index shifts are equal.** -/
theorem tunnelInfimum_eq_of_transport (hm : RoadTransport h env env' Rm Rm' a b dm)
    (hp : RoadTransport h env env' Rp Rp' c d dp) (gm gp u₀ v₀ : ℝ) (hu₀ : Rm.1.2 u₀ ∈ Icc a b)
    (hv₀ : Rp.1.2 v₀ ∈ Icc c d)
    (henv : ∀ q : TunnelPath Rm Rp a b c d D, ∀ e ∈ Closure.crossingEdges q.path, env' e = env e)
    (henv' : ∀ q : TunnelPath Rm' Rp' a b c d D, ∀ e ∈ Closure.crossingEdges q.path,
      env e = env' e) :
    tunnelInfimum h env' Rm' Rp' gm gp (u₀ + dm) (v₀ + dp) a b c d D =
      tunnelInfimum h env Rm Rp gm gp u₀ v₀ a b c d D := by
  refine le_antisymm (tunnelInfimum_le_of_transport hm hp gm gp u₀ v₀ hu₀ hv₀ henv) ?_
  have hu₀' : Rm'.1.2 (u₀ + dm) ∈ Icc a b := (hm.mem_shift u₀).mpr hu₀
  have hv₀' : Rp'.1.2 (v₀ + dp) ∈ Icc c d := (hp.mem_shift v₀).mpr hv₀
  have h' := tunnelInfimum_le_of_transport hm.symm hp.symm gm gp (u₀ + dm) (v₀ + dp) hu₀' hv₀'
    henv'
  have e1 : u₀ + (dm : ℝ) + ((-dm : ℤ) : ℝ) = u₀ := by push_cast; ring
  have e2 : v₀ + (dp : ℝ) + ((-dp : ℤ) : ℝ) = v₀ := by push_cast; ring
  rwa [e1, e2] at h'

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess
