/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Faces.Obligations.Positive.EdgeChoice
public import AhlbergHoffman.A2.Faces.Obligations.Positive.EdgeChoiceAuxGeometry
public import AhlbergHoffman.A2.Faces.Obligations.Positive.JoinedLine
public import AhlbergHoffman.A2.Faces.Obligations.Positive.AncestorsInSide
public import AhlbergHoffman.A2.Faces.Obligations.Positive.ThreeColourFace
public import AhlbergHoffman.A2.Faces.Obligations.Positive.SideTest
public import AhlbergHoffman.A2.Faces.Obligations.Positive.ConeFarField
public import AhlbergHoffman.A2.Faces.Obligations.Positive.CalibratedLimit
public import AhlbergHoffman.A2.Faces.Obligations.Positive.ContactArc
public import AhlbergHoffman.A2.Faces.Obligations.Colors.AreaPos
public import AhlbergHoffman.A2.PartA.CommonDirAux
public import AhlbergHoffman.A2.PartA.EndCongrAux
public import AhlbergHoffman.A2.PartC.WedgeAux.LineSides
public import AhlbergHoffman.Infra.Shape.Theorem
public import AhlbergHoffman.Infra.Convex.Basic

/-!
# Helpers for the common-slope positive area (`exists_faceArea_pos_of_common_slope`)

Part one: the finiteness of the `d`-coloured sites on the far side of the joined line, from the
cone far-field argument (Part II, Section 5.3).  Part two (a separate file) assembles the
three-colour face.
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Faces

lemma commonSlopeAux_coalesce_symm {g h : ℕ → ℤ × ℤ} (hc : Coalesce g h) : Coalesce h g := by
  obtain ⟨a, b, hab⟩ := hc
  exact ⟨b, a, fun n => (hab n).symm⟩

lemma commonSlopeAux_coalesce_refl (g : ℕ → ℤ × ℤ) : Coalesce g g :=
  ⟨0, 0, fun _ => rfl⟩

/-- A ray `x` followed by a representative from `y` coalesces with the representative from `0`. -/
lemma commonSlopeAux_coalesce_cons {ω : Config} {G : ℤ × ℤ → ℕ → ℤ × ℤ}
    (hG : IsRepresentedEnd ω G) (x y : ℤ × ℤ) :
    Coalesce (fun k : ℕ => if k = 0 then x else G y (k - 1)) (G 0) := by
  obtain ⟨a, b, hab⟩ := hG.coalesce y 0
  refine ⟨a + 1, b, fun n => ?_⟩
  have h1 : a + 1 + n ≠ 0 := by omega
  have h2 : a + 1 + n - 1 = a + n := by omega
  simp only [h1, ite_false, h2]
  exact hab n

/-- Coalescing paths meet a third path in a finite set once one of them does. -/
lemma commonSlopeAux_finite_inter_of_coalesce {g g' h : ℕ → ℤ × ℤ} (hc : Coalesce g g')
    (hfin : (range g' ∩ range h).Finite) : (range g ∩ range h).Finite := by
  obtain ⟨i, j, hij⟩ := hc
  have hsub : range g ∩ range h ⊆ (g '' Set.Iio i) ∪ (range g' ∩ range h) := by
    rintro _ ⟨⟨m, rfl⟩, hm⟩
    by_cases hmi : m < i
    · exact Or.inl ⟨m, hmi, rfl⟩
    · right
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hmi)
      exact ⟨⟨j + n, (hij n).symm⟩, hm⟩
  exact (((Set.finite_Iio i).image g).union hfin).subset hsub

/-- The order of three ends is unchanged by replacing each ray by a coalescing one. -/
lemma commonSlopeAux_endsCCW_congr {a a' b b' c c' : ℕ → ℤ × ℤ} (ha : Coalesce a a')
    (hb : Coalesce b b') (hc : Coalesce c c') : EndsCCW a b c ↔ EndsCCW a' b' c' := by
  have rot : ∀ x y z : ℕ → ℤ × ℤ, EndsCCW x y z ↔ EndsCCW y z x :=
    fun x y z => ⟨fun h => h.rotate, fun h => h.rotate.rotate⟩
  have e1 := PartA.endsCCW_congr_coalesce_aux (h := b) (k := c) ha
  have e2 := PartA.endsCCW_congr_coalesce_aux (h := c) (k := a') hb
  have e3 := PartA.endsCCW_congr_coalesce_aux (h := a') (k := b') hc
  rw [e1, rot a' b c, e2, rot b' c a', e3, rot c' a' b']

/-- A Busemann function linear to `r` in the sense of `BusemannLinearTo` is linear for any
Busemann function of the same path. -/
lemma commonSlopeAux_linear {ω : Config} {g : ℕ → ℤ × ℤ} {B : ℤ × ℤ → ℤ × ℤ → ℝ}
    {r : Plane →L[ℝ] ℝ} (hB : IsBusemann ω g B) (h : BusemannLinearTo ω g r) :
    Tendsto (fun y : ℤ × ℤ => |B 0 y - r (toPlane y)| / ‖toPlane y‖) cofinite (𝓝 0) := by
  obtain ⟨B', hB', hl⟩ := h
  have hBB : B' = B := by
    funext x y
    exact tendsto_nhds_unique (hB' x y) (hB x y)
  rwa [hBB] at hl

end AhlbergHoffman.A2.Faces
