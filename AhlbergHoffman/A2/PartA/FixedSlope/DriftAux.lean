/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.FixedSlope.BasicAux
public import AhlbergHoffman.A2.PartA.FixedSlope.MetricAux
public import AhlbergHoffman.Infra.Convex.Ray
public import AhlbergHoffman.R418.Deductions.Basic
public import AhlbergHoffman.R418.Rayb.Busemann
public import AhlbergHoffman.A2.PartA.CompareAuxCone
public import AhlbergHoffman.R418.Trap.Walk
public import AhlbergHoffman.A2.PartA.FixedSlope.DriftAuxBasic
import all AhlbergHoffman.A2.PartA.FixedSlope.DriftAuxBasic

/-!
# Restricted Busemann drift for a fixed half-plane

An ordinary ray with a specified linear Busemann slope determines a restricted Busemann
function in the half-plane containing it. The boundary values have the same sublinear drift.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.A2.PartA

local notation "Z2" => (ℤ × ℤ)
private theorem fixed_boundary_S_modulus (S : ℤ → ℝ) {m ε : ℝ}
    (hS : Tendsto (fun j : ℤ => (S j - m * (j : ℝ)) / |(j : ℝ)|) cofinite (𝓝 0))
    (hε : 0 < ε) :
    ∃ δ > 0, ∃ J : ℝ, ∀ i k : ℤ, J ≤ |(i : ℝ)| →
      |((k - i : ℤ) : ℝ)| ≤ δ * |(i : ℝ)| → |S k - S i| ≤ ε * |(i : ℝ)| := by
  let η := ε / 8
  have hη : 0 < η := by dsimp [η]; positivity
  have hSabs : Tendsto (fun j : ℤ => |S j - m * (j : ℝ)| / |(j : ℝ)|)
      cofinite (𝓝 0) := by
    simpa [abs_div] using hS.abs
  obtain ⟨K, hK0, hK⟩ := fixed_exists_linearError_bound
    (f := fun j => S j - m * (j : ℝ)) hSabs hη
  let δ := min (1 / 2) (ε / (8 * (|m| + 1)))
  have hδ : 0 < δ := by
    dsimp [δ]
    positivity
  have hδle : δ ≤ 1 / 2 := min_le_left _ _
  have hmδ : |m| * δ ≤ ε / 8 := by
    have hδ' : δ ≤ ε / (8 * (|m| + 1)) := min_le_right _ _
    calc
      |m| * δ ≤ |m| * (ε / (8 * (|m| + 1))) :=
        mul_le_mul_of_nonneg_left hδ' (abs_nonneg m)
      _ ≤ ε / 8 := by
        have hmplus : 0 ≤ |m| / (|m| + 1) := by positivity
        have hmfrac : |m| / (|m| + 1) ≤ 1 := by
          apply (div_le_one (by positivity)).2
          linarith [abs_nonneg m]
        calc
          |m| * (ε / (8 * (|m| + 1))) =
              (ε / 8) * (|m| / (|m| + 1)) := by
                field_simp
          _ ≤ ε / 8 := mul_le_of_le_one_right (by positivity) hmfrac
  refine ⟨δ, hδ, 8 * K / ε, fun i k hi hik => ?_⟩
  have hiabs : 0 ≤ |(i : ℝ)| := abs_nonneg _
  have hkabs : |(k : ℝ)| ≤ |(i : ℝ)| + |((k - i : ℤ) : ℝ)| := by
    have heqZ : k = i + (k - i) := by omega
    have heq : (k : ℝ) = (i : ℝ) + ((k - i : ℤ) : ℝ) := by exact_mod_cast heqZ
    rw [heq]
    exact abs_add_le _ _
  have hkabs' : |(k : ℝ)| ≤ (1 + δ) * |(i : ℝ)| := by linarith only [hkabs, hik]
  have hresk := hK k
  have hresi := hK i
  have hdiff : S k - S i =
      (S k - m * (k : ℝ)) - (S i - m * (i : ℝ)) + m * ((k - i : ℤ) : ℝ) := by
    rw [Int.cast_sub]
    ring
  calc
    |S k - S i| ≤ |S k - m * (k : ℝ)| + |S i - m * (i : ℝ)| +
        |m| * |((k - i : ℤ) : ℝ)| := by
          rw [hdiff]
          calc
            |(S k - m * (k : ℝ)) - (S i - m * (i : ℝ)) +
                m * ((k - i : ℤ) : ℝ)| ≤
                |(S k - m * (k : ℝ)) - (S i - m * (i : ℝ))| +
                  |m * ((k - i : ℤ) : ℝ)| := abs_add_le _ _
            _ ≤ |S k - m * (k : ℝ)| + |S i - m * (i : ℝ)| +
                  |m| * |((k - i : ℤ) : ℝ)| := by
                    rw [abs_mul]
                    have hab : |(S k - m * (k : ℝ)) - (S i - m * (i : ℝ))| ≤
                        |S k - m * (k : ℝ)| + |S i - m * (i : ℝ)| := by
                      rw [sub_eq_add_neg]
                      calc
                        |(S k - m * (k : ℝ)) + -(S i - m * (i : ℝ))| ≤
                            |S k - m * (k : ℝ)| + |-(S i - m * (i : ℝ))| :=
                          abs_add_le _ _
                        _ = |S k - m * (k : ℝ)| + |S i - m * (i : ℝ)| := by
                          rw [abs_neg]
                    exact add_le_add hab le_rfl
    _ ≤ η * |(k : ℝ)| + K + (η * |(i : ℝ)| + K) +
        |m| * (δ * |(i : ℝ)|) := by
          gcongr
    _ ≤ ε * |(i : ℝ)| := by
          have hconst : 2 * K ≤ ε / 4 * |(i : ℝ)| := by
            have hi' := (div_le_iff₀ hε).1 hi
            linarith only [hi']
          have hdist : |m| * |((k - i : ℤ) : ℝ)| ≤ ε / 8 * |(i : ℝ)| := by
            calc
              |m| * |((k - i : ℤ) : ℝ)| ≤ |m| * (δ * |(i : ℝ)|) :=
                mul_le_mul_of_nonneg_left hik (abs_nonneg m)
              _ = (|m| * δ) * |(i : ℝ)| := by ring
              _ ≤ ε / 8 * |(i : ℝ)| :=
                mul_le_mul_of_nonneg_right hmδ hiabs
          have hkres := hresk
          have hires := hresi
          have hkterm : η * |(k : ℝ)| ≤ η * ((1 + δ) * |(i : ℝ)|) :=
            mul_le_mul_of_nonneg_left hkabs' hη.le
          dsimp only [η] at hkterm ⊢
          linarith only [hconst, hkterm, mul_le_mul_of_nonneg_right hmδ hiabs,
            mul_nonneg hε.le hiabs, mul_nonneg (mul_nonneg hε.le hiabs) (sub_nonneg.2 hδle)]

private theorem fixed_exists_linearError_bound_plane {f : Z2 → ℝ}
    (h : Tendsto (fun x => |f x| / ‖toPlane x‖) cofinite (𝓝 0))
    {η : ℝ} (hη : 0 < η) :
    ∃ K, 0 ≤ K ∧ ∀ x, |f x| ≤ η * ‖toPlane x‖ + K := by
  have hnorm : Tendsto (fun x : Z2 => ‖toPlane x‖) cofinite atTop :=
    R418.tendsto_norm_toPlane_cofinite
  have hev : ∀ᶠ x : Z2 in cofinite,
      |f x| / ‖toPlane x‖ < η ∧ 0 < ‖toPlane x‖ :=
    (h.eventually (gt_mem_nhds hη)).and (hnorm.eventually_gt_atTop 0)
  let F : Finset Z2 := (Filter.eventually_cofinite.1 hev).toFinset
  have hF : ∀ x, x ∉ F → |f x| / ‖toPlane x‖ < η ∧ 0 < ‖toPlane x‖ := by
    intro x hx
    simpa [F] using hx
  let K : ℝ := ∑ x ∈ F, |f x|
  refine ⟨K, ?_, fun x => ?_⟩
  · dsimp [K]
    exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  · by_cases hx : x ∈ F
    · have hsingle : |f x| ≤ K := by
        dsimp [K]
        exact Finset.single_le_sum (f := fun y : Z2 => |f y|)
          (fun _ _ => abs_nonneg _) hx
      have hηx : 0 ≤ η * ‖toPlane x‖ := mul_nonneg hη.le (norm_nonneg _)
      linarith
    · obtain ⟨hsmall, hxpos⟩ := hF x hx
      have hsmall' : |f x| < η * ‖toPlane x‖ := (div_lt_iff₀ hxpos).1 hsmall
      exact hsmall'.le.trans (le_add_of_nonneg_right
        (Finset.sum_nonneg fun _ _ => abs_nonneg _))

private theorem fixed_boundary_injective (n a : Z2) (hn : n ∈ eightNormals)
    (p : ℤ → fixedHalfPlane n a) (hp : fixedBoundaryParam n a p) :
    Function.Injective (fun j : ℤ => (p j : Z2)) := by
  intro i k hik
  have hcoords : i • fixedTau n = k • fixedTau n := by
    have h := congrArg (fun z : Z2 => z - (p 0 : Z2)) hik
    simpa [fixed_boundary_point_add n a p hp i,
      fixed_boundary_point_add n a p hp k] using h
  simp only [eightNormals, Set.mem_insert_iff, Set.mem_singleton_iff] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [fixedTau] at hcoords <;> omega

private theorem fixed_absorb_boundary_visit {κ ε τ η A aj d : ℝ}
    (hκ : 0 < κ) (hε : 0 < ε) (hτ : 0 ≤ τ) (hη0 : 0 ≤ η)
    (haj : 0 ≤ aj) (hd : 0 ≤ d)
    (hηκ : η ≤ κ / (4 * (τ + 1)))
    (hηε : η ≤ ε * κ / (32 * (τ + 1)))
    (hJ : 8 * A / (κ * ε) ≤ aj)
    (hmain : κ * d ≤ A + 4 * η * τ * aj + 2 * η * τ * d) :
    d ≤ ε * aj := by
  have hηκ' : η * (4 * (τ + 1)) ≤ κ :=
    (le_div_iff₀ (by positivity)).1 hηκ
  have hηε' : η * (32 * (τ + 1)) ≤ ε * κ :=
    (le_div_iff₀ (by positivity)).1 hηε
  have hAbsorb : 2 * η * τ ≤ κ / 2 := by nlinarith only [hηκ', hτ, hη0]
  have hWindow : 8 * η * τ ≤ ε * κ / 4 := by nlinarith only [hηε', hτ, hη0, hε, hκ]
  have hhalf : κ / 2 * d ≤ A + 4 * η * τ * aj := by
    have habsorbd := mul_le_mul_of_nonneg_right hAbsorb hd
    have hleft : κ / 2 * d ≤ κ * d - 2 * η * τ * d := by
      nlinarith only [habsorbd]
    linarith [hmain]
  have hconstant : 2 * A / κ ≤ ε / 4 * aj := by
    have hj' := (div_le_iff₀ (mul_pos hκ hε)).1 hJ
    rw [div_le_iff₀ hκ]
    nlinarith only [hj']
  have hdle' : d ≤ 2 * A / κ + 8 * η * τ / κ * aj := by
    have hhalf' : κ * d ≤ 2 * A + 8 * η * τ * aj := by nlinarith only [hhalf]
    calc
      d ≤ (2 * A + 8 * η * τ * aj) / κ := by
        apply (le_div_iff₀ hκ).2
        simpa [mul_comm] using hhalf'
      _ = 2 * A / κ + 8 * η * τ / κ * aj := by
        field_simp
  have hcoeff' : 8 * η * τ / κ ≤ ε / 4 := by
    rw [div_le_iff₀ hκ]
    nlinarith only [hWindow]
  have hcoeff'' := mul_le_mul_of_nonneg_right hcoeff' haj
  have hconstant' : 2 * A / κ ≤ ε / 4 * aj := hconstant
  have hfinal : d ≤ ε / 2 * aj := by
    nlinarith only [hconstant', hdle', hcoeff'']
  exact hfinal.trans (by nlinarith only [hε, haj])

private theorem fixed_boundary_visit_defect_bound {ω : Config} (μ : PlaneNorm)
    (r : Plane →L[ℝ] ℝ) (n : Z2) (κ : ℝ)
    (hgap : ∀ s : ℝ,
      κ * |s| ≤ μ.1 (s • toPlane (fixedTau n)) - r (s • toPlane (fixedTau n)))
    (a : Z2) (p : ℤ → fixedHalfPlane n a) (hp : fixedBoundaryParam n a p)
    {g : ℕ → Z2} {B0 : Z2 → Z2 → ℝ} (hB0 : IsBusemann ω g B0)
    {η : ℝ} (Kshape Klin : ℝ)
    (hshapeBound : ∀ x y : Z2,
      |(passageTime ω x y : ℝ) - μ.1 (toPlane y - toPlane x)| ≤
        η * (‖toPlane x‖ + ‖toPlane y‖) + Kshape)
    (hlinBound : ∀ z : Z2,
      |B0 0 z - r (toPlane z)| ≤ η * ‖toPlane z‖ + Klin)
    (j k : ℤ)
    (hvisit : (passageTime ω (p j : Z2) (p k : Z2) : ℝ) -
      B0 (p j : Z2) (p k : Z2) ≤ 1) :
    κ * |((k - j : ℤ) : ℝ)| ≤
      2 * η * (‖toPlane (p j : Z2)‖ + ‖toPlane (p k : Z2)‖) +
        (1 + Kshape + 2 * Klin) := by
  let E : Z2 → ℝ := fun z => B0 0 z - r (toPlane z)
  have hdisp : toPlane (p k : Z2) - toPlane (p j : Z2) =
      ((k - j : ℤ) : ℝ) • toPlane (fixedTau n) := by
    rw [fixed_boundary_point_add n a p hp k, fixed_boundary_point_add n a p hp j,
      R418.toPlane_add, R418.toPlane_zsmul, R418.toPlane_add, R418.toPlane_zsmul]
    module
  have hadd := R418.isBusemann_add hB0 0 (p j : Z2) (p k : Z2)
  have hBsubtract : B0 (p j : Z2) (p k : Z2) =
      B0 0 (p k : Z2) - B0 0 (p j : Z2) := by linarith
  have hlinEq : B0 (p j : Z2) (p k : Z2) - r
      (((k - j : ℤ) : ℝ) • toPlane (fixedTau n)) = E (p k : Z2) - E (p j : Z2) := by
    rw [hBsubtract, ← hdisp, map_sub]
    dsimp [E]
    ring
  have hlinErr : B0 (p j : Z2) (p k : Z2) - r
      (toPlane (p k : Z2) - toPlane (p j : Z2)) ≤
      η * (‖toPlane (p j : Z2)‖ + ‖toPlane (p k : Z2)‖) + 2 * Klin := by
    rw [hdisp, hlinEq]
    have hjlin := hlinBound (p j : Z2)
    have hklin := hlinBound (p k : Z2)
    have := le_abs_self (E (p k : Z2))
    have := neg_le_abs (E (p j : Z2))
    dsimp [E] at *
    linarith
  have hshapeErr : μ.1 (toPlane (p k : Z2) - toPlane (p j : Z2)) -
      (passageTime ω (p j : Z2) (p k : Z2) : ℝ) ≤
      η * (‖toPlane (p j : Z2)‖ + ‖toPlane (p k : Z2)‖) + Kshape := by
    have hs := hshapeBound (p j : Z2) (p k : Z2)
    have hneg := neg_le_abs
      ((passageTime ω (p j : Z2) (p k : Z2) : ℝ) -
        μ.1 (toPlane (p k : Z2) - toPlane (p j : Z2)))
    linarith
  have hgap' := hgap ((k - j : ℤ) : ℝ)
  have hlinErrScalar := hlinErr
  rw [hdisp] at hlinErrScalar
  have hshapeErrScalar := hshapeErr
  rw [hdisp] at hshapeErrScalar
  have hbound : μ.1 (toPlane (p k : Z2) - toPlane (p j : Z2)) -
      r (toPlane (p k : Z2) - toPlane (p j : Z2)) ≤
      2 * η * (‖toPlane (p j : Z2)‖ + ‖toPlane (p k : Z2)‖) +
        (1 + Kshape + 2 * Klin) := by
    rw [hdisp]
    linarith [hgap', hvisit, hlinErrScalar, hshapeErrScalar]
  have hbound' : κ * |((k - j : ℤ) : ℝ)| ≤
      2 * η * (‖toPlane (p j : Z2)‖ + ‖toPlane (p k : Z2)‖) +
        (1 + Kshape + 2 * Klin) := by
    calc
      κ * |((k - j : ℤ) : ℝ)| ≤
          μ.1 (((k - j : ℤ) : ℝ) • toPlane (fixedTau n)) -
            r (((k - j : ℤ) : ℝ) • toPlane (fixedTau n)) := hgap'
      _ ≤ 2 * η * (‖toPlane (p j : Z2)‖ + ‖toPlane (p k : Z2)‖) +
          (1 + Kshape + 2 * Klin) := by simpa [hdisp] using hbound
  exact hbound'

private theorem fixed_boundary_visit_close {ω : Config} (μ : PlaneNorm)
    (hshape : R418.UniformShape μ ω) (r : Plane →L[ℝ] ℝ)
    (n : Z2) (κ : ℝ) (hκ : 0 < κ)
    (hgap : ∀ s : ℝ,
      κ * |s| ≤ μ.1 (s • toPlane (fixedTau n)) - r (s • toPlane (fixedTau n)))
    (a : Z2) (p : ℤ → fixedHalfPlane n a) (hp : fixedBoundaryParam n a p)
    {g : ℕ → Z2} {B0 : Z2 → Z2 → ℝ} (hB0 : IsBusemann ω g B0)
    (hlinear : Tendsto (fun z : Z2 => |B0 0 z - r (toPlane z)| / ‖toPlane z‖)
      cofinite (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ J : ℝ, ∀ j k : ℤ, J ≤ |(j : ℝ)| →
      (passageTime ω (p j : Z2) (p k : Z2) : ℝ) - B0 (p j : Z2) (p k : Z2) ≤ 1 →
      |((k - j : ℤ) : ℝ)| ≤ ε * |(j : ℝ)| := by
  let τ := ‖toPlane (fixedTau n)‖
  let η := min (κ / (4 * (τ + 1))) (ε * κ / (32 * (τ + 1)))
  have hτ : 0 ≤ τ := norm_nonneg _
  have hη : 0 < η := by
    dsimp [η]
    positivity
  obtain ⟨Kshape, hKshape0, hshapeBound⟩ := hshape η hη
  obtain ⟨Klin, hKlin0, hlinBound⟩ :=
    fixed_exists_linearError_bound_plane (f := fun z => B0 0 z - r (toPlane z)) hlinear hη
  let A : ℝ := 1 + Kshape + 2 * Klin + 4 * η * ‖toPlane (p 0 : Z2)‖
  have hA : 0 < A := by
    dsimp [A]
    positivity
  let J : ℝ := 8 * A / (κ * ε)
  have hJ : 0 ≤ J := by
    dsimp [J]
    positivity
  refine ⟨J, fun j k hj hvisit => ?_⟩
  let d := |((k - j : ℤ) : ℝ)|
  let aj := |(j : ℝ)|
  have hd0 : 0 ≤ d := abs_nonneg _
  have hdefect := fixed_boundary_visit_defect_bound μ r n κ hgap a p hp hB0
    Kshape Klin hshapeBound hlinBound j k hvisit
  have hkj : |(k : ℝ)| ≤ aj + d := by
    have heqZ : k = j + (k - j) := by omega
    have heq : (k : ℝ) = (j : ℝ) + ((k - j : ℤ) : ℝ) := by exact_mod_cast heqZ
    rw [heq]
    exact abs_add_le _ _
  have hnormj := fixed_boundary_norm_bound n a p hp j
  have hnormk := fixed_boundary_norm_bound n a p hp k
  have hnormsum : ‖toPlane (p j : Z2)‖ + ‖toPlane (p k : Z2)‖ ≤
      2 * ‖toPlane (p 0 : Z2)‖ + τ * (2 * aj + d) := by
    calc
      _ ≤ (‖toPlane (p 0 : Z2)‖ + aj * τ) +
          (‖toPlane (p 0 : Z2)‖ + |(k : ℝ)| * τ) := add_le_add hnormj hnormk
      _ ≤ 2 * ‖toPlane (p 0 : Z2)‖ + τ * (2 * aj + d) := by
        linarith only [mul_le_mul_of_nonneg_left hkj hτ]
  have hmain : κ * d ≤ A + 4 * η * τ * aj + 2 * η * τ * d := by
    have hmulnorm : 2 * η * (‖toPlane (p j : Z2)‖ + ‖toPlane (p k : Z2)‖) ≤
        2 * η * (2 * ‖toPlane (p 0 : Z2)‖ + τ * (2 * aj + d)) :=
      mul_le_mul_of_nonneg_left hnormsum (show 0 ≤ 2 * η by positivity)
    calc
      κ * d ≤ 2 * η * (‖toPlane (p j : Z2)‖ + ‖toPlane (p k : Z2)‖) +
          (1 + Kshape + 2 * Klin) := hdefect
      _ ≤ 2 * η * (2 * ‖toPlane (p 0 : Z2)‖ + τ * (2 * aj + d)) +
          (1 + Kshape + 2 * Klin) := add_le_add_left hmulnorm _
      _ = A + 4 * η * τ * aj + 2 * η * τ * d := by
        dsimp [A]
        ring
  have hηκ : η ≤ κ / (4 * (τ + 1)) := min_le_left _ _
  have hηε : η ≤ ε * κ / (32 * (τ + 1)) := min_le_right _ _
  exact fixed_absorb_boundary_visit hκ hε hτ hη.le (abs_nonneg (j : ℝ)) hd0
    hηκ hηε hj hmain

private theorem fixed_last_boundary_visit (n : Z2) (hn : n ∈ eightNormals)
    (a : Z2) (p : ℤ → fixedHalfPlane n a) (hp : fixedBoundaryParam n a p)
    {j : ℤ} {v : Z2} (q : grid.Walk (p j : Z2) v)
    (hv : normalCoord n (p 0 : Z2) < normalCoord n v) :
    ∃ t ≤ q.length, ∃ k : ℤ, q.getVert t = (p k : Z2) ∧
      ∀ z ∈ (q.drop t).support, z ∈ fixedHalfPlane n a := by
  let b := normalCoord n (p 0 : Z2)
  let I : Finset ℕ := (Finset.range (q.length + 1)).filter
    (fun i => normalCoord n (q.getVert i) ≤ b)
  have hzero : 0 ∈ I := by
    have hstart : q.getVert 0 = (p j : Z2) := by simp
    have hlevel : normalCoord n (p j : Z2) = normalCoord n (p 0 : Z2) := by
      rw [fixed_boundary_level n a hn p hp j, fixed_boundary_level n a hn p hp 0]
    simp only [I, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, by simp [b, hstart, hlevel]⟩
  have hInonempty : I.Nonempty := ⟨0, hzero⟩
  let t := I.max' hInonempty
  have htmem : t ∈ I := Finset.max'_mem I hInonempty
  have htle : t ≤ q.length := by
    have := (Finset.mem_filter.mp htmem).1
    simp only [Finset.mem_range] at this
    omega
  have htlevel : normalCoord n (q.getVert t) ≤ b := (Finset.mem_filter.mp htmem).2
  have hlast : ∀ s, t < s → s ≤ q.length →
      b < normalCoord n (q.getVert s) := by
    intro s hts hsle
    by_contra hnot
    have hsI : s ∈ I := by
      simp only [I, Finset.mem_filter, Finset.mem_range]
      omega
    have hsmax := Finset.le_max' I s hsI
    omega
  have htnotend : t < q.length := by
    by_contra hnot
    have htend : t = q.length := by omega
    rw [htend, SimpleGraph.Walk.getVert_length] at htlevel
    exact (not_lt_of_ge htlevel) (by simpa [b] using hv)
  have hnext : b < normalCoord n (q.getVert (t + 1)) := by
    apply hlast (t + 1) (by omega) (by omega)
  have hstep := fixed_normal_step_abs n hn (q.adj_getVert_succ htnotend)
  have hstep' := abs_le.mp hstep
  have htlevelEq : normalCoord n (q.getVert t) = b := by
    dsimp [b] at hnext htlevel hstep'
    omega
  obtain ⟨k, hk⟩ := fixed_boundary_index n a hn p hp (q.getVert t) (by
    rw [htlevelEq])
  have hbase : normalCoord n a ≤ b := by
    change normalCoord n a ≤ normalCoord n (p 0 : Z2)
    rw [fixed_boundary_level n a hn p hp 0]
    have hcut : 0 ≤ cutThickness n := by
      simp only [cutThickness]
      split_ifs <;> omega
    omega
  refine ⟨t, htle, k, hk.symm, ?_⟩
  intro z hz
  rw [q.drop_support_eq_support_drop_min] at hz
  simp only [Nat.min_eq_left htle] at hz
  obtain ⟨i, hi, hzi⟩ := List.mem_iff_getElem.mp hz
  have hi' : i < q.length + 1 - t := by
    simpa [q.length_support] using hi
  have hmem : t + i < q.support.length := by
    rw [q.length_support]
    omega
  have hidx : t + i ≤ q.length := by omega
  have hzi' : q.support[t + i]'hmem = z := by
    simpa only [List.getElem_drop] using hzi
  have hzVert : q.getVert (t + i) = z := by
    calc
      q.getVert (t + i) = q.support[t + i]'hmem :=
        q.getVert_eq_support_getElem hidx
      _ = z := hzi'
  change normalCoord n a ≤ normalCoord n z
  rw [← hzVert]
  by_cases hi0 : i = 0
  · subst i
    simp only [Nat.add_zero, htlevelEq]
    exact hbase
  · exact hbase.trans (hlast (t + i) (by omega) hidx).le

private theorem fixed_boundary_visit_defect_from_geodesic {ω : Config}
    {g : ℕ → Z2} (hg : IsRay ω g) {B0 : Z2 → Z2 → ℝ}
    (hB0 : IsBusemann ω g B0) (p : ℤ → Z2) {j k : ℤ} {N t : ℕ}
    (q : grid.Walk (p j) (g N)) (hq : IsGeodesic ω q)
    (hvisit : q.getVert t = p k)
    (hN : (passageTime ω (p j) (g N) : ℝ) - passageTime ω (g 0) (g N) ≤
      B0 (p j) (g 0) + 1) :
    (passageTime ω (p j) (p k) : ℝ) - B0 (p j) (p k) ≤ 1 := by
  have htakeGeo := R418.Trap.isGeodesic_take hq t
  have hdropGeo := R418.Trap.isGeodesic_drop hq t
  have htake : (passageTime ω (p j) (p k) : ℝ) = walkCost ω (q.take t) := by
    change walkCost ω (q.take t) = passageTime ω (p j) (q.getVert t) at htakeGeo
    have hT := congrArg (passageTime ω (p j)) hvisit
    have hEq : walkCost ω (q.take t) = passageTime ω (p j) (p k) := htakeGeo.trans hT
    exact_mod_cast hEq.symm
  have hdrop : (passageTime ω (p k) (g N) : ℝ) = walkCost ω (q.drop t) := by
    change walkCost ω (q.drop t) = passageTime ω (q.getVert t) (g N) at hdropGeo
    have hT := congrArg (fun z : Z2 => passageTime ω z (g N)) hvisit
    have hEq : walkCost ω (q.drop t) = passageTime ω (p k) (g N) := hdropGeo.trans hT
    exact_mod_cast hEq.symm
  have hqcost : (passageTime ω (p j) (g N) : ℝ) = walkCost ω q := by
    exact_mod_cast hq.symm
  have hsplit : (walkCost ω (q.take t) : ℝ) + walkCost ω (q.drop t) =
      walkCost ω q := by
    exact_mod_cast R418.Trap.walkCost_take_add_drop ω q t
  have hpassageAdd : (passageTime ω (p j) (g N) : ℝ) =
      passageTime ω (p j) (p k) + passageTime ω (p k) (g N) := by
    calc
      (passageTime ω (p j) (g N) : ℝ) = walkCost ω q := hqcost
      _ = walkCost ω (q.take t) + walkCost ω (q.drop t) := hsplit.symm
      _ = (passageTime ω (p j) (p k) : ℝ) + passageTime ω (p k) (g N) := by
        rw [← htake, ← hdrop]
  have hfull : B0 (p k) (g 0) ≤
      (passageTime ω (p k) (g N) : ℝ) - passageTime ω (g 0) (g N) := by
    refine le_of_tendsto (hB0 (p k) (g 0)) ?_
    filter_upwards [eventually_ge_atTop N] with M hNM
    have htri : (passageTime ω (p k) (g M) : ℝ) ≤
        (passageTime ω (p k) (g N) : ℝ) + (passageTime ω (g N) (g M) : ℝ) := by
      exact_mod_cast Shape.passageTime_triangle ω (p k) (g N) (g M)
    have hadd := fixed_passageTime_ray_add hg (Nat.zero_le N) hNM
    linarith
  have hBadd := R418.isBusemann_add hB0 (p j) (p k) (g 0)
  linarith

private theorem fixed_full_normalized_ge {ω : Config} {g : ℕ → Z2}
    (hg : IsRay ω g) {B0 : Z2 → Z2 → ℝ} (hB0 : IsBusemann ω g B0)
    (x : Z2) (N : ℕ) :
    B0 x (g 0) ≤ (passageTime ω x (g N) : ℝ) - passageTime ω (g 0) (g N) := by
  refine le_of_tendsto (hB0 x (g 0)) ?_
  filter_upwards [eventually_ge_atTop N] with M hNM
  have htri : (passageTime ω x (g M) : ℝ) ≤
      (passageTime ω x (g N) : ℝ) + (passageTime ω (g N) (g M) : ℝ) := by
    exact_mod_cast Shape.passageTime_triangle ω x (g N) (g M)
  have hadd := fixed_passageTime_ray_add hg (Nat.zero_le N) hNM
  linarith

private theorem fixed_restricted_eq_of_admissible_geodesic {ω : Config}
    (n : Z2) (a : Z2)
    (x y : fixedHalfPlane n a) {q : grid.Walk (x : Z2) (y : Z2)}
    (hq : IsGeodesic ω q) (hqH : ∀ z ∈ q.support, z ∈ fixedHalfPlane n a) :
    fixedD ω n a x y = (passageTime ω (x : Z2) (y : Z2) : ℝ) := by
  have htimeENN : fixedRestrictedTime ω (fixedHalfPlane n a) x y =
      (passageTime ω (x : Z2) (y : Z2) : ℝ≥0∞) := by
    apply le_antisymm
    · change (⨅ q : {q : grid.Walk (x : Z2) (y : Z2) //
        ∀ z ∈ q.support, z ∈ fixedHalfPlane n a}, (walkCost ω q.1 : ℝ≥0∞)) ≤ _
      calc
        (⨅ q' : {q' : grid.Walk (x : Z2) (y : Z2) //
          ∀ z ∈ q'.support, z ∈ fixedHalfPlane n a}, (walkCost ω q'.1 : ℝ≥0∞)) ≤
            (walkCost ω q : ℝ≥0∞) := iInf_le_of_le ⟨q, hqH⟩ le_rfl
        _ = (passageTime ω (x : Z2) (y : Z2) : ℝ≥0∞) := by
          change walkCost ω q = passageTime ω (x : Z2) (y : Z2) at hq
          exact_mod_cast hq
    · change (passageTime ω (x : Z2) (y : Z2) : ℝ≥0∞) ≤
        ⨅ q : {q : grid.Walk (x : Z2) (y : Z2) //
          ∀ z ∈ q.support, z ∈ fixedHalfPlane n a}, (walkCost ω q.1 : ℝ≥0∞)
      apply le_iInf
      intro q'
      exact ENNReal.coe_le_coe.mpr (Shape.passageTime_le_walkCost ω q'.1)
  exact congrArg ENNReal.toReal htimeENN

private theorem fixed_full_le_restricted {ω : Config}
    (n : Z2) (hn : n ∈ eightNormals) (a : Z2) {g : ℕ → fixedHalfPlane n a}
    (x : fixedHalfPlane n a) (k : ℕ) :
    (passageTime ω (x : Z2) (g k : Z2) : ℝ) ≤ fixedD ω n a x (g k) := by
  have hleENN : (passageTime ω (x : Z2) (g k : Z2) : ℝ≥0∞) ≤
      fixedRestrictedTime ω (fixedHalfPlane n a) x (g k) := by
    change (passageTime ω (x : Z2) (g k : Z2) : ℝ≥0∞) ≤
      ⨅ q : {q : grid.Walk (x : Z2) (g k : Z2) //
        ∀ z ∈ q.support, z ∈ fixedHalfPlane n a}, (walkCost ω q.1 : ℝ≥0∞)
    apply le_iInf
    intro q
    exact ENNReal.coe_le_coe.mpr (Shape.passageTime_le_walkCost ω q.1)
  dsimp [fixedD]
  exact ENNReal.toReal_mono (fixed_restrictedTime_finite n hn a x (g k)) hleENN

private theorem fixed_restrictedLimit_boundary_upper {ω : Config}
    (hω : IsMetricConfig ω) (μ : PlaneNorm) (hshape : R418.UniformShape μ ω)
    (r : Plane →L[ℝ] ℝ) (hr : IsSupporting μ r)
    (n : Z2) (hn : n ∈ eightNormals)
    (hpos : ∀ u ∈ contactArc μ r,
      0 < (n.1 : ℝ) * u 0 + (n.2 : ℝ) * u 1)
    (κ : ℝ) (hκ : 0 < κ)
    (hgap : ∀ s : ℝ,
      κ * |s| ≤ μ.1 (s • toPlane (fixedTau n)) - r (s • toPlane (fixedTau n)))
    (a : Z2) (p : ℤ → fixedHalfPlane n a) (hp : fixedBoundaryParam n a p)
    (S : ℤ → ℝ)
    (hbound : ∀ i j : ℤ, i ≤ j →
      (fixedRestrictedTime ω (fixedHalfPlane n a) (p i) (p j)).toReal ≤ S j - S i)
    (hS : ∃ m : ℝ,
      Tendsto (fun j : ℤ => (S j - m * (j : ℝ)) / |(j : ℝ)|) cofinite (𝓝 0))
    (g : ℕ → fixedHalfPlane n a)
    (hg : IsRay ω (fixedUnderlying g)) {B0 : Z2 → Z2 → ℝ}
    (hB0 : IsBusemann ω (fixedUnderlying g) B0)
    (hlinear : Tendsto (fun z : Z2 => |B0 0 z - r (toPlane z)| / ‖toPlane z‖)
      cofinite (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ J : ℝ, ∀ j : ℤ, J ≤ |(j : ℝ)| →
      fixedRestrictedLimit ω n a g (p j) ≤ B0 (p j : Z2) (fixedUnderlying g 0) +
        1 + ε * |(j : ℝ)| := by
  obtain ⟨m, hS⟩ := hS
  obtain ⟨δ, hδ, Jmod, hmod⟩ := fixed_boundary_S_modulus S hS hε
  obtain ⟨Jclose, hclose⟩ := fixed_boundary_visit_close μ hshape r n κ hκ hgap
    a p hp hB0 hlinear hδ
  have hforward := fixed_linearRay_normal_escape hω μ hshape r hr n hpos hg
    ⟨B0, hB0, hlinear⟩
  let J := max Jmod Jclose
  refine ⟨J, fun j hj => ?_⟩
  have hjmod : Jmod ≤ |(j : ℝ)| := (le_max_left _ _).trans hj
  have hjclose : Jclose ≤ |(j : ℝ)| := (le_max_right _ _).trans hj
  have hlimit := fixed_tendsto_restrictedLimit hω n hn a hg (p j)
  apply le_of_tendsto hlimit
  have hnormal : ∀ᶠ N : ℕ in atTop,
      normalCoord n (p 0 : Z2) < normalCoord n (g N : Z2) :=
    hforward.eventually_gt_atTop _
  have hpotential : Tendsto
      (fun N : ℕ => (passageTime ω (p j : Z2) (g N : Z2) : ℝ) -
        passageTime ω (fixedUnderlying g 0) (g N : Z2)) atTop
      (𝓝 (B0 (p j : Z2) (fixedUnderlying g 0))) := hB0 (p j : Z2) (fixedUnderlying g 0)
  have hpotentialEvent : ∀ᶠ N : ℕ in atTop,
      (passageTime ω (p j : Z2) (g N : Z2) : ℝ) -
        passageTime ω (fixedUnderlying g 0) (g N : Z2) <
        B0 (p j : Z2) (fixedUnderlying g 0) + 1 :=
    hpotential.eventually (Iio_mem_nhds (by linarith))
  filter_upwards [hnormal, hpotentialEvent] with N hNlevel hNpot
  obtain ⟨q, hq, -⟩ := hω.2.2 (p j : Z2) (g N : Z2)
  obtain ⟨t, -, k, hvisit, htailH⟩ :=
    fixed_last_boundary_visit n hn a p hp q hNlevel
  have hvisitDef := fixed_boundary_visit_defect_from_geodesic hg hB0
    (fun i : ℤ => (p i : Z2)) q hq hvisit hNpot.le
  have hindex := hclose j k hjclose hvisitDef
  have hsum := hmod j k hjmod hindex
  have hprefix : fixedD ω n a (p j) (p k) ≤ |S k - S j| := by
    by_cases hjk : j ≤ k
    · have hb := hbound j k hjk
      have hb' : fixedD ω n a (p j) (p k) ≤ S k - S j := by simpa [fixedD] using hb
      exact hb'.trans (le_abs_self _)
    · have hkj : k ≤ j := by omega
      have hb := hbound k j hkj
      have hb' : fixedD ω n a (p k) (p j) ≤ S j - S k := by simpa [fixedD] using hb
      calc
        fixedD ω n a (p j) (p k) = fixedD ω n a (p k) (p j) :=
          fixed_restrictedTime_symm n a (p j) (p k)
        _ ≤ S j - S k := hb'
        _ = -(S k - S j) := by ring
        _ ≤ |S k - S j| := neg_le_abs _
  let qtail : grid.Walk (p k : Z2) (g N : Z2) := (q.drop t).copy hvisit rfl
  have hqtail : IsGeodesic ω qtail := by
    change walkCost ω ((q.drop t).copy hvisit rfl) =
      passageTime ω (p k : Z2) (g N : Z2)
    rw [Glue.walkCost_copy]
    have hdrop := R418.Trap.isGeodesic_drop hq t
    change walkCost ω (q.drop t) = passageTime ω (q.getVert t) (g N : Z2) at hdrop
    have hT := congrArg (fun z : Z2 => passageTime ω z (g N : Z2)) hvisit
    exact hdrop.trans hT
  have hqtailH : ∀ z ∈ qtail.support, z ∈ fixedHalfPlane n a := by
    intro z hz
    have hz' : z ∈ (q.drop t).support := by simpa [qtail] using hz
    exact htailH z hz'
  have htail := fixed_restricted_eq_of_admissible_geodesic n a (p k) (g N)
    (q := qtail) hqtail hqtailH
  have hroot : fixedD ω n a (g 0) (g N) =
      (passageTime ω (fixedUnderlying g 0) (g N : Z2) : ℝ) := by
    simpa using fixed_restricted_ray_time_eq hg 0 N
  have htakeGeo := R418.Trap.isGeodesic_take hq t
  have hdropGeo := R418.Trap.isGeodesic_drop hq t
  have htake : (passageTime ω (p j : Z2) (p k : Z2) : ℝ) =
      walkCost ω (q.take t) := by
    change walkCost ω (q.take t) = passageTime ω (p j : Z2) (q.getVert t) at htakeGeo
    have hT := congrArg (passageTime ω (p j : Z2)) hvisit
    exact_mod_cast (htakeGeo.trans hT).symm
  have hdrop : (passageTime ω (p k : Z2) (g N : Z2) : ℝ) =
      walkCost ω (q.drop t) := by
    change walkCost ω (q.drop t) = passageTime ω (q.getVert t) (g N : Z2) at hdropGeo
    have hT := congrArg (fun z : Z2 => passageTime ω z (g N : Z2)) hvisit
    exact_mod_cast (hdropGeo.trans hT).symm
  have hqcost : (passageTime ω (p j : Z2) (g N : Z2) : ℝ) = walkCost ω q := by
    exact_mod_cast hq.symm
  have hsplit : (walkCost ω (q.take t) : ℝ) + walkCost ω (q.drop t) = walkCost ω q := by
    exact_mod_cast R418.Trap.walkCost_take_add_drop ω q t
  have hpassageAdd : (passageTime ω (p j : Z2) (g N : Z2) : ℝ) =
      passageTime ω (p j : Z2) (p k : Z2) + passageTime ω (p k : Z2) (g N : Z2) := by
    calc
      (passageTime ω (p j : Z2) (g N : Z2) : ℝ) = walkCost ω q := hqcost
      _ = walkCost ω (q.take t) + walkCost ω (q.drop t) := hsplit.symm
      _ = (passageTime ω (p j : Z2) (p k : Z2) : ℝ) +
          passageTime ω (p k : Z2) (g N : Z2) := by rw [← htake, ← hdrop]
  have htriangle := fixed_restrictedTime_triangle hω n hn a (p j) (p k) (g N)
  have hDupper : fixedD ω n a (p j) (g N) - fixedD ω n a (g 0) (g N) ≤
      (passageTime ω (p j : Z2) (g N : Z2) : ℝ) -
        passageTime ω (fixedUnderlying g 0) (g N : Z2) + |S k - S j| := by
    rw [htail] at htriangle
    have hprefix' : fixedD ω n a (p j) (p k) -
        (passageTime ω (p j : Z2) (p k : Z2) : ℝ) ≤ |S k - S j| := by
      have htime_nonneg : 0 ≤ (passageTime ω (p j : Z2) (p k : Z2) : ℝ) := by positivity
      linarith [hprefix, htime_nonneg]
    rw [hroot]
    rw [hpassageAdd]
    linarith [htriangle, hprefix']
  linarith [hDupper, hNpot.le, hsum]

theorem fixed_restricted_drift
    {ω : Config} (hω : IsMetricConfig ω) (μ : PlaneNorm)
    (hshape : R418.UniformShape μ ω) (r : Plane →L[ℝ] ℝ) (hr : IsSupporting μ r)
    (n : Z2) (hn : n ∈ eightNormals)
    (hpos : ∀ u ∈ contactArc μ r,
      0 < (n.1 : ℝ) * u 0 + (n.2 : ℝ) * u 1)
    (κ : ℝ) (hκ : 0 < κ)
    (hgap : ∀ s : ℝ,
      κ * |s| ≤ μ.1 (s • toPlane (fixedTau n)) - r (s • toPlane (fixedTau n)))
    (a : Z2) (p : ℤ → fixedHalfPlane n a) (hp : fixedBoundaryParam n a p)
    (S : ℤ → ℝ)
    (hbound : ∀ i j : ℤ, i ≤ j →
      (fixedRestrictedTime ω (fixedHalfPlane n a) (p i) (p j)).toReal ≤ S j - S i)
    (hS : ∃ m : ℝ,
      Tendsto (fun j : ℤ => (S j - m * (j : ℝ)) / |(j : ℝ)|) cofinite (𝓝 0))
    (g : ℕ → fixedHalfPlane n a) (hg : IsRay ω (fixedUnderlying g))
    (hlinear : BusemannLinearTo ω (fixedUnderlying g) r) :
    ∃ B : fixedHalfPlane n a → fixedHalfPlane n a → ℝ,
      fixedRestrictedLimits ω (fixedHalfPlane n a) g B ∧ fixedBoundaryDrift r n p B := by
  obtain ⟨B0, hB0, hlinear⟩ := hlinear
  let L : fixedHalfPlane n a → ℝ := fixedRestrictedLimit ω n a g
  let B : fixedHalfPlane n a → fixedHalfPlane n a → ℝ := fun x y => L x - L y
  have hlimits : fixedRestrictedLimits ω (fixedHalfPlane n a) g B := by
    intro x y
    have hx := fixed_tendsto_restrictedLimit hω n hn a hg x
    have hy := fixed_tendsto_restrictedLimit hω n hn a hg y
    have hxy := hx.sub hy
    refine hxy.congr fun k => ?_
    simp only [fixedD]
    ring
  let D : fixedHalfPlane n a → ℝ := fun x => L x - B0 (x : Z2) (fixedUnderlying g 0)
  have hDnonneg (x : fixedHalfPlane n a) : 0 ≤ D x := by
    have hlimit := fixed_tendsto_restrictedLimit hω n hn a hg x
    have hpoint (N : ℕ) : B0 (x : Z2) (fixedUnderlying g 0) ≤
        fixedD ω n a x (g N) - fixedD ω n a (g 0) (g N) := by
      have hfull := fixed_full_normalized_ge hg hB0 (x : Z2) N
      have hrestricted := fixed_full_le_restricted (ω := ω) n hn a (g := g) x N
      have hroot : fixedD ω n a (g 0) (g N) =
          (passageTime ω (fixedUnderlying g 0) (g N : Z2) : ℝ) := by
        simpa using fixed_restricted_ray_time_eq hg 0 N
      rw [hroot]
      exact hfull.trans (by linarith [hrestricted])
    have hL : B0 (x : Z2) (fixedUnderlying g 0) ≤ L x := by
      have hLneg : -L x ≤ -(B0 (x : Z2) (fixedUnderlying g 0)) := by
        refine le_of_tendsto hlimit.neg ?_
        filter_upwards [] with N
        exact neg_le_neg (hpoint N)
      linarith
    exact sub_nonneg.mpr hL
  have hAbs : Tendsto (fun j : ℤ => |(j : ℝ)|) cofinite atTop := by
    apply (tendsto_norm_comp_cofinite_atTop_of_isClosedEmbedding
      Int.isClosedEmbedding_coe_real).congr'
    filter_upwards [] with j
    exact Real.norm_eq_abs (j : ℝ)
  have hDdrift : Tendsto
      (fun j : ℤ => |D (p 0) - D (p j)| / |(j : ℝ)|) cofinite (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let ε' := ε / 2
    have hε' : 0 < ε' := by dsimp [ε']; positivity
    obtain ⟨J, hupper⟩ := fixed_restrictedLimit_boundary_upper hω μ hshape r hr n hn
      hpos κ hκ hgap a p hp S hbound hS g hg hB0 hlinear hε'
    have hlargeJ := hAbs.eventually_gt_atTop J
    have hlargeC := hAbs.eventually_gt_atTop (2 * (D (p 0) + 1) / ε)
    filter_upwards [hlargeJ, hlargeC] with j hj hjC
    have hD0nonneg := hDnonneg (p 0)
    have hthreshold : 0 < 2 * (D (p 0) + 1) / ε := by positivity
    have hjpos : 0 < |(j : ℝ)| := lt_trans hthreshold hjC
    have hDjupper : D (p j) ≤ 1 + ε' * |(j : ℝ)| := by
      have h := hupper j hj.le
      dsimp [D, L] at h ⊢
      linarith
    have hDjnonneg := hDnonneg (p j)
    have hnum : |D (p 0) - D (p j)| ≤ D (p 0) + 1 + ε' * |(j : ℝ)| := by
      calc
        |D (p 0) - D (p j)| ≤ D (p 0) + D (p j) := by
          rw [abs_le]
          constructor <;> linarith [hD0nonneg, hDjnonneg]
        _ ≤ D (p 0) + (1 + ε' * |(j : ℝ)|) := by linarith
        _ = D (p 0) + 1 + ε' * |(j : ℝ)| := by ring
    have hCsmall : D (p 0) + 1 < ε / 2 * |(j : ℝ)| := by
      have := (div_lt_iff₀ hε).1 hjC
      linarith only [this]
    have hquot : |D (p 0) - D (p j)| / |(j : ℝ)| < ε := by
      rw [div_lt_iff₀ hjpos]
      calc
        |D (p 0) - D (p j)| ≤ D (p 0) + 1 + ε' * |(j : ℝ)| := hnum
        _ < ε * |(j : ℝ)| := by dsimp only [ε']; linarith only [hCsmall]
    have hquotNonneg : 0 ≤ |D (p 0) - D (p j)| / |(j : ℝ)| :=
      div_nonneg (abs_nonneg _) (abs_nonneg _)
    simpa [Real.dist_eq, abs_of_nonneg hquotNonneg] using hquot
  have hpInjective : Function.Injective (fun j : ℤ => (p j : Z2)) :=
    fixed_boundary_injective n a hn p hp
  have hpCofinite : Tendsto (fun j : ℤ => (p j : Z2)) cofinite cofinite :=
    hpInjective.tendsto_cofinite
  have hlinearP := hlinear.comp hpCofinite
  have hlinearDrift : Tendsto
      (fun j : ℤ => |B0 0 (p j : Z2) - r (toPlane (p j : Z2))| / |(j : ℝ)|)
      cofinite (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let τ := ‖toPlane (fixedTau n)‖
    let η := ε / (2 * (τ + 1))
    have hτ : 0 ≤ τ := norm_nonneg _
    have hτplus : 0 < τ + 1 := by dsimp [τ]; positivity
    have hη : 0 < η := by dsimp [η]; positivity
    have hlinEv := hlinearP.eventually (gt_mem_nhds hη)
    have hpnonzero := hpCofinite.eventually (eventually_cofinite_ne (0 : Z2))
    have hjlarge := hAbs.eventually_gt_atTop ‖toPlane (p 0 : Z2)‖
    filter_upwards [hlinEv, hpnonzero, hjlarge] with j hlinj hjnz hjmag
    have hnorm0nonneg : 0 ≤ ‖toPlane (p 0 : Z2)‖ := norm_nonneg _
    have hjpos : 0 < |(j : ℝ)| := lt_of_le_of_lt hnorm0nonneg hjmag
    have hnormpos : 0 < ‖toPlane (p j : Z2)‖ :=
      norm_pos_iff.mpr (Shape.toPlane_ne_zero hjnz)
    have hratio : |B0 0 (p j : Z2) - r (toPlane (p j : Z2))| /
        ‖toPlane (p j : Z2)‖ < η := by simpa using hlinj
    have hnum := (div_lt_iff₀ hnormpos).1 hratio
    have hnormBound := fixed_boundary_norm_bound n a p hp j
    have hnormBound' : ‖toPlane (p j : Z2)‖ ≤ |(j : ℝ)| * (τ + 1) := by
      dsimp [τ] at hnormBound ⊢
      linarith only [hnormBound, hjmag]
    have hnum' : |B0 0 (p j : Z2) - r (toPlane (p j : Z2))| <
        η * (|(j : ℝ)| * (τ + 1)) := by
      exact hnum.trans_le (mul_le_mul_of_nonneg_left hnormBound' hη.le)
    have hquot : |B0 0 (p j : Z2) - r (toPlane (p j : Z2))| /
        |(j : ℝ)| < ε := by
      rw [div_lt_iff₀ hjpos]
      calc
        |B0 0 (p j : Z2) - r (toPlane (p j : Z2))| <
            η * (|(j : ℝ)| * (τ + 1)) := hnum'
        _ = ε / 2 * |(j : ℝ)| := by dsimp [η]; field_simp
        _ < ε * |(j : ℝ)| := by linarith only [mul_pos hε hjpos]
    have hquotNonneg : 0 ≤ |B0 0 (p j : Z2) - r (toPlane (p j : Z2))| /
        |(j : ℝ)| := div_nonneg (abs_nonneg _) (abs_nonneg _)
    simpa [Real.dist_eq, abs_of_nonneg hquotNonneg] using hquot
  let C : ℝ := B0 (p 0 : Z2) 0 + r (toPlane (p 0 : Z2))
  have hbase (j : ℤ) : B0 (p 0 : Z2) (p j : Z2) -
      r (toPlane (j • fixedTau n)) = C +
        (B0 0 (p j : Z2) - r (toPlane (p j : Z2))) := by
    have hadd := R418.isBusemann_add hB0 (p 0 : Z2) 0 (p j : Z2)
    have hcoord : r (toPlane (p j : Z2)) =
        r (toPlane (p 0 : Z2)) + r (toPlane (j • fixedTau n)) := by
      calc
        r (toPlane (p j : Z2)) = r (toPlane (p 0 : Z2) + (j : ℝ) • toPlane (fixedTau n)) := by
          rw [fixed_boundary_point_add n a p hp j, R418.toPlane_add, R418.toPlane_zsmul]
        _ = r (toPlane (p 0 : Z2)) + r ((j : ℝ) • toPlane (fixedTau n)) := map_add r _ _
        _ = r (toPlane (p 0 : Z2)) + r (toPlane (j • fixedTau n)) := by
          rw [R418.toPlane_zsmul]
    calc
      B0 (p 0 : Z2) (p j : Z2) - r (toPlane (j • fixedTau n)) =
          B0 (p 0 : Z2) 0 + B0 0 (p j : Z2) - r (toPlane (j • fixedTau n)) := by rw [hadd]
      _ = C + (B0 0 (p j : Z2) - r (toPlane (p j : Z2))) := by
        rw [hcoord]
        dsimp [C]
        ring
  have hconst : Tendsto (fun j : ℤ => |C| / |(j : ℝ)|) cofinite (𝓝 0) := by
    simpa using (tendsto_const_nhds.div_atTop hAbs : Tendsto
      (fun j : ℤ => |C| / |(j : ℝ)|) cofinite (𝓝 0))
  have hfullDrift : Tendsto
      (fun j : ℤ => |B0 (p 0 : Z2) (p j : Z2) - r (toPlane (j • fixedTau n))| /
        |(j : ℝ)|) cofinite (𝓝 0) := by
    have hsum := hconst.add hlinearDrift
    have hsum0 : Tendsto (fun j : ℤ => |C| / |(j : ℝ)| +
        |B0 0 (p j : Z2) - r (toPlane (p j : Z2))| / |(j : ℝ)|)
        cofinite (𝓝 0) := by simpa using hsum
    have hsumNeg : Tendsto (fun j : ℤ => -(|C| / |(j : ℝ)| +
        |B0 0 (p j : Z2) - r (toPlane (p j : Z2))| / |(j : ℝ)|)) cofinite (𝓝 0) := by
      simpa using hsum0.neg
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hsumNeg hsum0 ?_ ?_
    · exact Eventually.of_forall fun j => by
        have hnonneg : 0 ≤ |B0 (p 0 : Z2) (p j : Z2) - r (toPlane (j • fixedTau n))| /
            |(j : ℝ)| := div_nonneg (abs_nonneg _) (abs_nonneg _)
        have hsumNonneg : 0 ≤ |C| / |(j : ℝ)| +
            |B0 0 (p j : Z2) - r (toPlane (p j : Z2))| / |(j : ℝ)| :=
          add_nonneg (div_nonneg (abs_nonneg _) (abs_nonneg _))
            (div_nonneg (abs_nonneg _) (abs_nonneg _))
        linarith
    · exact Eventually.of_forall fun j => by
        have habs := abs_add_le C (B0 0 (p j : Z2) - r (toPlane (p j : Z2)))
        have hdiv := div_le_div_of_nonneg_right habs (abs_nonneg (j : ℝ))
        rw [hbase j]
        simpa only [add_div] using hdiv
  have hBdrift : fixedBoundaryDrift r n p B := by
    change Tendsto (fun j : ℤ => |B (p 0) (p j) - r (toPlane (j • fixedTau n))| /
      |(j : ℝ)|) cofinite (𝓝 0)
    have hdecomp (j : ℤ) : B (p 0) (p j) - r (toPlane (j • fixedTau n)) =
        (B0 (p 0 : Z2) (p j : Z2) - r (toPlane (j • fixedTau n))) +
          (D (p 0) - D (p j)) := by
      have hadd := R418.isBusemann_add hB0 (p 0 : Z2) (p j : Z2) (fixedUnderlying g 0)
      dsimp [B, D, L]
      rw [hadd]
      ring
    have hsum := hfullDrift.add hDdrift
    have hsum0 : Tendsto (fun j : ℤ =>
        |B0 (p 0 : Z2) (p j : Z2) - r (toPlane (j • fixedTau n))| / |(j : ℝ)| +
          |D (p 0) - D (p j)| / |(j : ℝ)|) cofinite (𝓝 0) := by simpa using hsum
    have hsumNeg : Tendsto (fun j : ℤ => -(
        |B0 (p 0 : Z2) (p j : Z2) - r (toPlane (j • fixedTau n))| / |(j : ℝ)| +
          |D (p 0) - D (p j)| / |(j : ℝ)|)) cofinite (𝓝 0) := by
      simpa using hsum0.neg
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hsumNeg hsum0 ?_ ?_
    · exact Eventually.of_forall fun j => by
        have hnonneg : 0 ≤ |B (p 0) (p j) - r (toPlane (j • fixedTau n))| /
            |(j : ℝ)| := div_nonneg (abs_nonneg _) (abs_nonneg _)
        have hsumNonneg : 0 ≤
            |B0 (p 0 : Z2) (p j : Z2) - r (toPlane (j • fixedTau n))| / |(j : ℝ)| +
              |D (p 0) - D (p j)| / |(j : ℝ)| :=
          add_nonneg (div_nonneg (abs_nonneg _) (abs_nonneg _))
            (div_nonneg (abs_nonneg _) (abs_nonneg _))
        linarith
    · exact Eventually.of_forall fun j => by
        have habs := abs_add_le
          (B0 (p 0 : Z2) (p j : Z2) - r (toPlane (j • fixedTau n)))
          (D (p 0) - D (p j))
        have hdiv := div_le_div_of_nonneg_right habs (abs_nonneg (j : ℝ))
        rw [hdecomp j]
        simpa only [add_div] using hdiv
  exact ⟨B, hlimits, hBdrift⟩

end AhlbergHoffman.A2.PartA
