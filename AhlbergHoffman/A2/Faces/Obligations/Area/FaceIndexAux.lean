/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Faces.Core.Colors
public import AhlbergHoffman.A2.Faces.Core.Calibration
public import AhlbergHoffman.A2.Faces.Obligations.Colors.StrictColourRay
public import AhlbergHoffman.A2.Faces.Obligations.Order.FaceRays
public import AhlbergHoffman.A2.PartA.EndCongrAux
public import AhlbergHoffman.A2.Core.Ends

/-!
# Helpers for the face index

Three corners of a face with three distinct strict colours carry these colours in a cyclic rotation
of `0, 1, 2` (Part II, Section 5.1): the representatives of the three colours
keep their colours, hence are disjoint, hence their ends are in the order of the corners, and the
ends of the three colours are in counterclockwise order only for a cyclic rotation.
-/

public section

open Set

namespace AhlbergHoffman.A2.Faces

/-- Three ends in counterclockwise order `e 0, e 1, e 2`: if `e p, e q, e r` for distinct `p, q, r`
are again in counterclockwise order, then `(p, q, r)` is a cyclic rotation of `(0, 1, 2)`. -/
theorem faceIndexAux_cyclic_of_endsCCW (e : Fin 3 → ℕ → ℤ × ℤ)
    (hccw : EndsCCW (e 0) (e 1) (e 2)) (p q r : Fin 3) (hpq : p ≠ q) (hqr : q ≠ r)
    (hpr : p ≠ r) (h : EndsCCW (e p) (e q) (e r)) : q = p + 1 ∧ r = q + 1 := by
  revert hpq hqr hpr h
  fin_cases p <;> fin_cases q <;> fin_cases r <;> intro hpq hqr hpr h <;>
    first
    | decide
    | exact absurd rfl hpq
    | exact absurd rfl hqr
    | exact absurd rfl hpr
    | exact absurd h hccw.not_swap
    | exact absurd h.rotate hccw.not_swap
    | exact absurd h.rotate.rotate hccw.not_swap

/-- The order of ends is unchanged by replacing each of the three rays by a coalescing ray. -/
theorem faceIndexAux_endsCCW_congr {a a' b b' c c' : ℕ → ℤ × ℤ} (ha : Coalesce a a')
    (hb : Coalesce b b') (hc : Coalesce c c') : EndsCCW a b c → EndsCCW a' b' c' := by
  intro h
  have e1 := (PartA.endsCCW_congr_coalesce_aux (h := b) (k := c) ha).mp h
  have e2 := (PartA.endsCCW_congr_coalesce_aux (h := c) (k := a') hb).mp e1.rotate
  have e3 := (PartA.endsCCW_congr_coalesce_aux (h := a') (k := b') hc).mp e2.rotate
  exact e3.rotate

/-- If three corners of the unit face `unitFace z`, in counterclockwise order, have three distinct
strict colours, then the colours (in the order of the corners) are a cyclic rotation of `0, 1, 2`. -/
theorem faceIndexAux_corner_colours (ω : Config) (hω : IsMetricConfig ω)
    (H : Fin 3 → ℤ × ℤ → ℕ → ℤ × ℤ) (B : Fin 3 → ℤ × ℤ → ℤ × ℤ → ℝ)
    (hH : ∀ i, IsRepresentedEnd ω (H i)) (hB : ∀ i, IsBusemann ω (H i 0) (B i))
    (hccw : EndsCCW (H 0 0) (H 1 0) (H 2 0))
    (S : Fin 3 → ℤ × ℤ → ℝ) (c : Fin 3 → ℝ) (hS : ∀ i w, S i w = B i 0 w + c i)
    (col : ℤ × ℤ → Fin 3) (z : ℤ × ℤ) (wi wj wk : ℤ × ℤ)
    (hsub : [wi, wj, wk].Sublist (unitFace z))
    (hi : IsStrictColor S (col wi) wi) (hj : IsStrictColor S (col wj) wj)
    (hk : IsStrictColor S (col wk) wk)
    (hij : col wi ≠ col wj) (hjk : col wj ≠ col wk) (hik : col wi ≠ col wk) :
    col wj = col wi + 1 ∧ col wk = col wj + 1 := by
  have hstrict : ∀ w, IsStrictColor S (col w) w → ∀ n, IsStrictColor S (col w) (H (col w) w n) :=
    fun w hw n => isStrictColor_along_representative ω H B hH hB S c hS (col w) w hw n
  have hdisj : ∀ u v, IsStrictColor S (col u) u → IsStrictColor S (col v) v → col u ≠ col v →
      Disjoint (range (H (col u) u)) (range (H (col v) v)) := by
    intro u v hu hv huv
    rw [Set.disjoint_left]
    rintro x ⟨a, rfl⟩ ⟨b, hb⟩
    exact huv ((hstrict u hu a).eq (hb ▸ hstrict v hv b))
  have hroot : ∀ i w, H i w 0 = w := fun i w => (hH i).apply_zero w
  have hends : EndsCCW (H (col wi) wi) (H (col wj) wj) (H (col wk) wk) :=
    endsCCW_of_disjoint_rays_at_face ω hω z (H (col wi) wi) (H (col wj) wj) (H (col wk) wk)
      (by rw [hroot]; exact (hH _).mem_rays wi) (by rw [hroot]; exact (hH _).mem_rays wj)
      (by rw [hroot]; exact (hH _).mem_rays wk)
      (by simpa only [hroot] using hsub) (hdisj wi wj hi hj hij) (hdisj wj wk hj hk hjk)
      (hdisj wi wk hi hk hik)
  have hends0 : EndsCCW (H (col wi) 0) (H (col wj) 0) (H (col wk) 0) :=
    faceIndexAux_endsCCW_congr ((hH _).coalesce wi 0) ((hH _).coalesce wj 0)
      ((hH _).coalesce wk 0) hends
  exact faceIndexAux_cyclic_of_endsCCW (fun i => H i 0) hccw (col wi) (col wj) (col wk) hij hjk
    hik hends0

end AhlbergHoffman.A2.Faces
