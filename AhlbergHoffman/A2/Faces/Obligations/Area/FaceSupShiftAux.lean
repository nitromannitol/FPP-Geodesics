/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Faces.Core.EndLists
public import AhlbergHoffman.A2.Faces.Core.Interpolation
public import AhlbergHoffman.A2.Faces.Obligations.Interpolation.PartsClosedWalkAux
public import AhlbergHoffman.A2.Shape.Basic
public import AhlbergHoffman.A2.Statements.LatticeShift
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Shifting the list sums of a face

Part II, Section 5.1. Translating the configuration by `z` replaces the potentials by
translates of the potentials plus constants, and the face by its translate. The constants drop out
of the closed integral, because `∮_W c dg = c Σ (g y - g x) = 0` along a closed walk:

* `faceSupShift_bondIntegral`: the bond integral of shifted potentials;
* `faceSupShift_loopIntegral`: the closed integral of shifted potentials along the shifted walk;
* `faceSupShift_listSum`: the list sum of a list of shifted potentials along the shifted face.
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace AhlbergHoffman.A2.Faces

/-- The fundamental theorem of calculus for the bond interpolation. -/
theorem faceSupShift_integral_deriv_bondPath (gx gy D : ℝ) :
    ∫ t in (0 : ℝ)..1, deriv (bondPath gx gy D) t = bondPath gx gy D 1 - bondPath gx gy D 0 :=
  (LipschitzOnWith.absolutelyContinuousOnInterval
    (LipschitzWith.lipschitzOnWith (bondParts_lipschitz gx gy D) (s := uIcc (0 : ℝ) 1))).integral_deriv_eq_sub

/-- The derivative of the bond interpolation is interval integrable. -/
theorem faceSupShift_intervalIntegrable_deriv_bondPath (gx gy D : ℝ) :
    IntervalIntegrable (deriv (bondPath gx gy D)) volume 0 1 :=
  (LipschitzOnWith.absolutelyContinuousOnInterval
    (LipschitzWith.lipschitzOnWith (bondParts_lipschitz gx gy D) (s := uIcc (0 : ℝ) 1))).intervalIntegrable_deriv

/-- The bond integral of potentials that are translates of dominated potentials up to constants. -/
theorem faceSupShift_bondIntegral (z : ℤ × ℤ) (ω : Config) (f g f' g' : ℤ × ℤ → ℝ) (c₁ c₂ : ℝ)
    (hf : ∀ w, f w = f' (w + z) + c₁) (hg : ∀ w, g w = g' (w + z) + c₂) (x y : ℤ × ℤ)
    (hg' : |g' (x + z) - g' (y + z)| ≤ (passageTime ω (x + z) (y + z) : ℝ)) :
    bondIntegral (latticeShift z ω) f g x y =
      bondIntegral ω f' g' (x + z) (y + z) + c₁ * (g' (y + z) - g' (x + z)) := by
  have hSf : stepFn (latticeShift z ω) f x y =
      fun t => stepFn ω f' (x + z) (y + z) t + c₁ := by
    funext t
    simp only [stepFn, passageTime_latticeShift, hf, bondPath_add_const]
  have hSg : stepFn (latticeShift z ω) g x y =
      fun t => stepFn ω g' (x + z) (y + z) t + c₂ := by
    funext t
    simp only [stepFn, passageTime_latticeShift, hg, bondPath_add_const]
  have hdg : deriv (stepFn (latticeShift z ω) g x y) = deriv (stepFn ω g' (x + z) (y + z)) := by
    rw [hSg]
    funext t
    exact deriv_add_const c₂
  have hcf : Continuous (stepFn ω f' (x + z) (y + z)) :=
    (bondParts_lipschitz (f' (x + z)) (f' (y + z)) (passageTime ω (x + z) (y + z) : ℝ)).continuous
  have h1 : IntervalIntegrable (fun t => stepFn ω f' (x + z) (y + z) t *
      deriv (stepFn ω g' (x + z) (y + z)) t) volume 0 1 :=
    bondParts_intervalIntegrable_mul_deriv hcf
      (bondParts_lipschitz (g' (x + z)) (g' (y + z)) (passageTime ω (x + z) (y + z) : ℝ)) 0 1
  have h2 : IntervalIntegrable (deriv (stepFn ω g' (x + z) (y + z))) volume 0 1 :=
    faceSupShift_intervalIntegrable_deriv_bondPath _ _ _
  have h3 : ∫ t in (0 : ℝ)..1, deriv (stepFn ω g' (x + z) (y + z)) t =
      g' (y + z) - g' (x + z) := by
    have := faceSupShift_integral_deriv_bondPath (g' (x + z)) (g' (y + z))
      (passageTime ω (x + z) (y + z) : ℝ)
    rw [bondPath_zero hg', bondPath_one hg'] at this
    exact this
  unfold bondIntegral
  rw [hSf, hdg]
  simp only [add_mul]
  rw [intervalIntegral.integral_add h1 (h2.const_mul c₁), intervalIntegral.integral_const_mul, h3]

/-- The telescoping sum of a function around a closed list vanishes. -/
theorem faceSupShift_sum_zip_rotate_sub {α : Type*} (W : List α) (h : α → ℝ) :
    ((W.zip (W.rotate 1)).map fun p => h p.2 - h p.1).sum = 0 := by
  have hlen : (W.rotate 1).length = W.length := List.length_rotate _ _
  have hs : ((W.zip (W.rotate 1)).map fun p => h p.2).sum = (W.map h).sum := by
    rw [← Function.comp_def h Prod.snd, ← List.map_map, List.map_snd_zip hlen.le, List.map_rotate]
    exact (List.rotate_perm _ _).sum_eq
  have hf : ((W.zip (W.rotate 1)).map fun p => h p.1).sum = (W.map h).sum := by
    rw [← Function.comp_def h Prod.fst, ← List.map_map, List.map_fst_zip hlen.ge]
  have hadd : ((W.zip (W.rotate 1)).map fun p => h p.2 - h p.1).sum +
      ((W.zip (W.rotate 1)).map fun p => h p.1).sum =
      ((W.zip (W.rotate 1)).map fun p => h p.2).sum := by
    rw [← List.sum_map_add]
    simp only [sub_add_cancel]
  linarith

/-- The closed integral of shifted potentials along a walk is the closed integral of the dominated
potentials along the shifted walk: the constants drop out. -/
theorem faceSupShift_loopIntegral (z : ℤ × ℤ) (ω : Config) (f g f' g' : ℤ × ℤ → ℝ) (c₁ c₂ : ℝ)
    (hf : ∀ w, f w = f' (w + z) + c₁) (hg : ∀ w, g w = g' (w + z) + c₂)
    (hg' : ∀ x y, |g' x - g' y| ≤ (passageTime ω x y : ℝ)) (W : List (ℤ × ℤ)) :
    loopIntegral (latticeShift z ω) f g W = loopIntegral ω f' g' (W.map (· + z)) := by
  have h1 : loopIntegral ω f' g' (W.map (· + z)) =
      ((W.zip (W.rotate 1)).map fun p => bondIntegral ω f' g' (p.1 + z) (p.2 + z)).sum := by
    unfold loopIntegral
    rw [← List.map_rotate, List.zip_map, List.map_map]
    rfl
  have h2 : loopIntegral (latticeShift z ω) f g W =
      ((W.zip (W.rotate 1)).map fun p => bondIntegral ω f' g' (p.1 + z) (p.2 + z) +
        c₁ * (g' (p.2 + z) - g' (p.1 + z))).sum := by
    unfold loopIntegral
    congr 1
    exact List.map_congr_left fun p _ =>
      faceSupShift_bondIntegral z ω f g f' g' c₁ c₂ hf hg p.1 p.2 (hg' _ _)
  rw [h1, h2, List.sum_map_add, List.sum_map_mul_left,
    faceSupShift_sum_zip_rotate_sub W (fun w => g' (w + z)), mul_zero, add_zero]

/-- The list sum of a list of shifted potentials along a face is the list sum of the dominated
potentials along the shifted face. -/
theorem faceSupShift_listSum (z : ℤ × ℤ) (ω : Config) {α : Type*} (L : List α)
    (F G : α → ℤ × ℤ → ℝ) (c : α → ℝ) (hFG : ∀ a ∈ L, ∀ w, F a w = G a (w + z) + c a)
    (hG : ∀ a ∈ L, ∀ x y, |G a x - G a y| ≤ (passageTime ω x y : ℝ)) (W : List (ℤ × ℤ)) :
    listSum (latticeShift z ω) (L.map F) W = listSum ω (L.map G) (W.map (· + z)) := by
  unfold listSum
  rw [← List.map_rotate, ← List.map_rotate, List.zip_map, List.zip_map, List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun q hq => ?_
  have hq1 : q.1 ∈ L := (List.of_mem_zip hq).1
  have hq2 : q.2 ∈ L := (List.mem_rotate.1 (List.of_mem_zip hq).2)
  exact faceSupShift_loopIntegral z ω (F q.1) (F q.2) (G q.1) (G q.2) (c q.1) (c q.2)
    (hFG q.1 hq1) (hFG q.2 hq2) (hG q.2 hq2) W

end AhlbergHoffman.A2.Faces
