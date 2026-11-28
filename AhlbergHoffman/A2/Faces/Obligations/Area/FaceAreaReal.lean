/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.A2.Surface.Coalesce
public import AhlbergHoffman.A2.Surface.SlopeCCW
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Core.Arrows
public import AhlbergHoffman.A2.Faces.Core.Interpolation
public import AhlbergHoffman.A2.Faces.Core.Colors
public import AhlbergHoffman.A2.Faces.Core.EndLists
public import AhlbergHoffman.A2.Faces.Core.Column
public import AhlbergHoffman.A2.Faces.Core.Collection
public import AhlbergHoffman.A2.Faces.Core.ShapeEvent
public import AhlbergHoffman.A2.Faces.Core.Calibration
public import AhlbergHoffman.A2.Faces.Obligations.Area.AreaAsCount
public import AhlbergHoffman.A2.Faces.Obligations.Area.CoareaArea
public import AhlbergHoffman.A2.Faces.Obligations.Interpolation.PartsClosedWalk
public import AhlbergHoffman.A2.Faces.Obligations.Area.FaceAreaRealAux

/-!
# Equation `eq:face-area`, real form
Part II, Section 5.1 and (5.3) (eq:face-area, in real form with its sign).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Faces

/-- **Equation `eq:face-area`, real form** (Part II, Section 5.1 and (5.3)). On a metric configuration, for three
represented ends in counterclockwise order with Busemann functions `B i`, the area of the offsets giving three strict
colours on a unit face is finite, and equals the (nonnegative) list sum
`∮ (φ_a dφ_b + φ_b dφ_d + φ_d dφ_a)` of the potentials `φ_i = B i 0`. -/
theorem faceArea_toReal_eq_listSum (ω : Config) (hω : IsMetricConfig ω)
    (H : Fin 3 → ℤ × ℤ → ℕ → ℤ × ℤ) (B : Fin 3 → ℤ × ℤ → ℤ × ℤ → ℝ)
    (hH : ∀ i, IsRepresentedEnd ω (H i)) (hB : ∀ i, IsBusemann ω (H i 0) (B i))
    (hccw : EndsCCW (H 0 0) (H 1 0) (H 2 0)) (z : ℤ × ℤ) :
    faceArea (B 0 0) (B 1 0) (B 2 0) (unitFace z) ≠ ⊤ ∧
      0 ≤ listSum ω [B 0 0, B 1 0, B 2 0] (unitFace z) ∧
      (faceArea (B 0 0) (B 1 0) (B 2 0) (unitFace z)).toReal =
        listSum ω [B 0 0, B 1 0, B 2 0] (unitFace z) := by
  classical
  have hdom : ∀ (i : Fin 3) (x y : ℤ × ℤ), |B i 0 x - B i 0 y| ≤ (passageTime ω x y : ℝ) := by
    intro i x y
    have hc := isCocycle_of_isBusemann (hB i) 0 x y
    have hd := isDominated_of_isBusemann (hB i) x y
    rw [abs_sub_comm, show B i 0 y - B i 0 x = B i x y by linarith]
    exact hd
  set t₀ : ℝ := -((unitFace z).map fun w => |B 0 0 w - B 2 0 w|).sum with ht₀def
  have ht₀ : ∀ w ∈ unitFace z, t₀ ≤ B 0 0 w - B 2 0 w := by
    intro w hw
    have h1 : |B 0 0 w - B 2 0 w| ≤ ((unitFace z).map fun w => |B 0 0 w - B 2 0 w|).sum :=
      List.single_le_sum (fun x hx => by
        obtain ⟨v, -, rfl⟩ := List.mem_map.mp hx
        exact abs_nonneg _) _ (List.mem_map_of_mem hw)
    have h2 := neg_abs_le (B 0 0 w - B 2 0 w)
    linarith
  set I : ℤ × ℤ → ℤ × ℤ → ℝ × ℝ → ℝ := fun x y p =>
    Set.indicator {q : ℝ × ℝ | IsStrictColor (offsetScores (B 0 0) (B 1 0) (B 2 0) q.1 q.2) 0 x ∧
      IsStrictColor (offsetScores (B 0 0) (B 1 0) (B 2 0) q.1 q.2) 1 y} (fun _ => (1 : ℝ)) p -
    Set.indicator {q : ℝ × ℝ | IsStrictColor (offsetScores (B 0 0) (B 1 0) (B 2 0) q.1 q.2) 1 x ∧
      IsStrictColor (offsetScores (B 0 0) (B 1 0) (B 2 0) q.1 q.2) 0 y} (fun _ => (1 : ℝ)) p
    with hIdef
  obtain ⟨hfin, hval⟩ := faceArea_toReal_eq_integral_transitions ω hω H B hH hB hccw z t₀ ht₀ I
    (fun x y p => rfl)
  have hmem : ∀ q ∈ (unitFace z).zip ((unitFace z).rotate 1),
      q.1 ∈ unitFace z ∧ q.2 ∈ unitFace z := fun q hq => by
    obtain ⟨h1, h2⟩ := List.of_mem_zip hq
    exact ⟨h1, List.mem_rotate.mp h2⟩
  have hbond : ∀ q ∈ (unitFace z).zip ((unitFace z).rotate 1),
      IntegrableOn (I q.1 q.2) {p : ℝ × ℝ | t₀ ≤ p.2} ∧
        ∫ p in {p : ℝ × ℝ | t₀ ≤ p.2}, I q.1 q.2 p =
          ∫ s in (B 1 0 q.1 - B 0 0 q.1)..(B 1 0 q.2 - B 0 0 q.2),
            ((if B 1 0 q.1 - B 0 0 q.1 ≤ B 1 0 q.2 - B 0 0 q.2 then
              min (B 0 0 q.1 - B 2 0 q.1) (B 1 0 q.2 - B 2 0 q.2 - s)
              else min (B 1 0 q.1 - B 2 0 q.1 - s) (B 0 0 q.2 - B 2 0 q.2)) - t₀) := fun q hq =>
    integral_bondTransition_eq (B 0 0) (B 1 0) (B 2 0) q.1 q.2 t₀ (ht₀ _ (hmem q hq).1)
      (ht₀ _ (hmem q hq).2) (I q.1 q.2) (fun p => rfl)
  obtain ⟨-, hsum⟩ := faceAreaReal_integral_list_sum (μ := volume.restrict {p : ℝ × ℝ | t₀ ≤ p.2})
    ((unitFace z).zip ((unitFace z).rotate 1)) (fun q p => I q.1 q.2 p)
    (fun q hq => (hbond q hq).1)
  have hpair : ∀ p ∈ (unitFace z).zip ((unitFace z).rotate 1), ∀ i : Fin 3,
      |B i 0 p.1 - B i 0 p.2| ≤ (passageTime ω p.1 p.2 : ℝ) := fun p _ i => hdom i p.1 p.2
  have hloop := faceAreaReal_sum_bond_integral ω (B 0 0) (B 1 0) (B 2 0) (unitFace z) t₀
    (fun p hp => hpair p hp 0) (fun p hp => hpair p hp 1) (fun p hp => hpair p hp 2)
  have haa := loopIntegral_add_swap ω (B 0 0) (B 0 0) (unitFace z)
    (fun p hp => hpair p hp 0) (fun p hp => hpair p hp 0)
  have hdb := loopIntegral_add_swap ω (B 2 0) (B 1 0) (unitFace z)
    (fun p hp => hpair p hp 2) (fun p hp => hpair p hp 1)
  have hls : listSum ω [B 0 0, B 1 0, B 2 0] (unitFace z) =
      loopIntegral ω (B 0 0) (B 1 0) (unitFace z) + loopIntegral ω (B 1 0) (B 2 0) (unitFace z) +
        loopIntegral ω (B 2 0) (B 0 0) (unitFace z) := by
    simp [listSum, List.rotate, add_assoc]
  have heq : (faceArea (B 0 0) (B 1 0) (B 2 0) (unitFace z)).toReal =
      listSum ω [B 0 0, B 1 0, B 2 0] (unitFace z) := by
    rw [hval, hsum, List.map_congr_left fun q hq => (hbond q hq).2, hloop, hls]
    linarith
  exact ⟨hfin, heq ▸ ENNReal.toReal_nonneg, heq⟩

end AhlbergHoffman.A2.Faces
