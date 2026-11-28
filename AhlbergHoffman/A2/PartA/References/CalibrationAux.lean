/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.References.BasicAux
public import AhlbergHoffman.R418.Rayb.Cocycle

/-!
# Endpoint slopes, reference construction: calibrated coalescing arrows

If all rooted arrow paths are calibrated and pairwise coalesce, the cocycle is the Busemann
function along each arrow path. For two test roots, compare both calibrations at a common point
in the tail shared with the chosen arrow path.
-/

@[expose] public section

open Filter
open scoped Topology

namespace AhlbergHoffman.A2.PartA

theorem isBusemann_of_calibrated_coalescing_arrows
    (ω : Config) (d : ℤ × ℤ → ℤ × ℤ) (b : ℤ × ℤ → ℤ × ℤ → ℝ) (hb : IsCocycle b)
    (hgeo : ∀ x, arrowPath d x ∈ rays ω x)
    (hcoal : ∀ x y, Coalesce (arrowPath d x) (arrowPath d y))
    (hcal : ∀ x i j, i ≤ j → b (arrowPath d x i) (arrowPath d x j) =
      (passageTime ω (arrowPath d x i) (arrowPath d x j) : ℝ)) :
    ∀ x, IsBusemann ω (arrowPath d x) b := by
  intro x
  obtain ⟨B, hB⟩ := R418.exists_isBusemann ω (hgeo x).2
  have hB_eq_b (u v : ℤ × ℤ) : B u v = b u v := by
    obtain ⟨i, j, hxu⟩ := hcoal x u
    obtain ⟨k, l, hxv⟩ := hcoal x v
    let z := arrowPath d x (i + k)
    have hzu : arrowPath d u (j + k) = z := by
      change arrowPath d u (j + k) = arrowPath d x (i + k)
      exact (hxu k).symm
    have hzv : arrowPath d v (l + i) = z := by
      change arrowPath d v (l + i) = arrowPath d x (i + k)
      calc
        arrowPath d v (l + i) = arrowPath d x (k + i) := (hxv i).symm
        _ = arrowPath d x (i + k) := by rw [Nat.add_comm]
    have hBu : IsBusemann ω (arrowPath d u) B :=
      R418.IsBusemann.of_coalesce hB (hcoal x u)
    have hBv : IsBusemann ω (arrowPath d v) B :=
      R418.IsBusemann.of_coalesce hB (hcoal x v)
    have hBcalu : B u z = (passageTime ω u z : ℝ) := by
      have h := R418.isBusemann_calibration hBu (hgeo u).2 (Nat.zero_le (j + k))
      simpa only [arrowPath_zero, hzu] using h
    have hBcalv : B v z = (passageTime ω v z : ℝ) := by
      have h := R418.isBusemann_calibration hBv (hgeo v).2 (Nat.zero_le (l + i))
      simpa only [arrowPath_zero, hzv] using h
    have hbcalu : b u z = (passageTime ω u z : ℝ) := by
      simpa only [arrowPath_zero, hzu] using hcal u 0 (j + k) (Nat.zero_le _)
    have hbcalv : b v z = (passageTime ω v z : ℝ) := by
      simpa only [arrowPath_zero, hzv] using hcal v 0 (l + i) (Nat.zero_le _)
    have hBdiag : B z z = 0 := by
      have h := R418.isBusemann_add hB z z z
      linarith
    have hBrev := R418.isBusemann_add hB z v z
    rw [hBdiag] at hBrev
    have hbdiag : b z z = 0 := by
      have h := hb z z z
      linarith
    have hbrev := hb z v z
    rw [hbdiag] at hbrev
    have hBadd := R418.isBusemann_add hB u z v
    have hbadd := hb u z v
    linarith
  intro u v
  rw [← hB_eq_b u v]
  exact hB u v

end AhlbergHoffman.A2.PartA
