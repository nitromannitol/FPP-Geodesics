/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCorridors3.CorridorTermBounds
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCorridors3.HFaceDetours
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCorridors2.DetourIntegrable
public import AhlbergHoffman.Strict.R415.Deterministic.Replacement.Walks
import Mathlib.Tactic

/-! # Exterior walks along roads

A detour value is at most the normalized corrected cost of any exterior walk between its endpoints
(`detour_le_walk`). Exterior walks are stable under `append` and `copy`; a forward portion of a road
is exterior when each of its vertices avoids every enlarged halo (`exteriorWalk_forwardPortion`).
A vertex avoids every halo when it is near a corridor column or row (`avoids_col`, `avoids_row`:
corridors are `Sp/2` from every site row and column), or when it is in the corridor cell of its
site and its h-level is below (`avoids_below`) or above (`avoids_above`) the site's halo band.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCorridors3

open Integrator Recipes Recipes.Access Closure.Proofs.PilotCorridors2

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

/-- **A detour value is at most the corrected cost of any exterior walk.** -/
theorem detour_le_walk (D : AccessDesign) (I : Run P p S) (o : Fin 2) (ty : TestType) (Sp : ℕ+)
    (v : Fin 2 → Fin (Sp : ℕ)) (ω : I.Ω) (x y : ℤ × ℤ) (gx gy : ℝ) (γ₀ : grid.Walk x y)
    (h₀ : RealizedAccess.exteriorWalk D I o ty Sp v γ₀) :
    RealizedAccess.detour D I o ty Sp v ω x y gx gy ≤
      Deterministic.Replacement.correctedPathCost I.f.h (RealizedAccess.environment I o ω) γ₀ gx gy /
        I.β := by
  have hβ := I.β_pos
  set m : ℝ := -I.f.h (toPlane y - toPlane x) - gy + gx with hm
  set r₀ : ℝ := (walkCost (RealizedAccess.environment I o ω) γ₀ : ℝ) -
    I.f.h (toPlane y - toPlane x) - gy + gx with hr₀
  set inf := ⨅ γ : grid.Walk x y, if RealizedAccess.exteriorWalk D I o ty Sp v γ then
    ((walkCost (RealizedAccess.environment I o ω) γ : ℝ) - I.f.h (toPlane y - toPlane x) - gy + gx :
      EReal) else ⊤ with hinf
  have hup : inf ≤ (r₀ : EReal) := by
    refine (iInf_le _ γ₀).trans ?_
    simp only [h₀, ↓reduceIte, hr₀]
    norm_cast
  have hlow : (m : EReal) ≤ inf := by
    refine le_iInf fun γ => ?_
    split_ifs
    · have hc : (0 : ℝ) ≤ (walkCost (RealizedAccess.environment I o ω) γ : ℝ) :=
        NNReal.coe_nonneg _
      have : m ≤ (walkCost (RealizedAccess.environment I o ω) γ : ℝ) -
          I.f.h (toPlane y - toPlane x) - gy + gx := by rw [hm]; linarith
      exact_mod_cast this
    · exact le_top
  have hne_top : inf ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top r₀) hup
  have hne_bot : inf ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot m) hlow
  have hcoe : ((inf.toReal : ℝ) : EReal) = inf := EReal.coe_toReal hne_top hne_bot
  have h2 : inf.toReal ≤ r₀ := by
    have := hup
    rw [← hcoe] at this
    exact_mod_cast this
  unfold RealizedAccess.detour
  rw [← hinf]
  exact div_le_div_of_nonneg_right h2 hβ.le

/-- A vertex avoids every enlarged halo of the sparse family. -/
def Avoids (D : AccessDesign) (I : Run P p S) (o : Fin 2) (ty : TestType) (Sp : ℕ+)
    (v : Fin 2 → Fin (Sp : ℕ)) (P : ℤ × ℤ) : Prop :=
  ∀ w : Site, (⌊cellCoord I o P 0⌋, ⌊cellCoord I o P 1⌋) ∉
    RealizedAccess.testCells { D with margin := D.margin + 2 } I o ty (sparseSite Sp v w)

theorem exteriorWalk_iff (D : AccessDesign) (I : Run P p S) (o : Fin 2) (ty : TestType) (Sp : ℕ+)
    (v : Fin 2 → Fin (Sp : ℕ)) {x y : ℤ × ℤ} (γ : grid.Walk x y) :
    RealizedAccess.exteriorWalk D I o ty Sp v γ ↔ ∀ k ≤ γ.length, Avoids D I o ty Sp v (γ.getVert k) :=
  Iff.rfl

theorem exteriorWalk_append (D : AccessDesign) (I : Run P p S) (o : Fin 2) (ty : TestType)
    (Sp : ℕ+) (v : Fin 2 → Fin (Sp : ℕ)) {x y z : ℤ × ℤ} (γ : grid.Walk x y) (δ : grid.Walk y z)
    (hγ : RealizedAccess.exteriorWalk D I o ty Sp v γ)
    (hδ : RealizedAccess.exteriorWalk D I o ty Sp v δ) :
    RealizedAccess.exteriorWalk D I o ty Sp v (γ.append δ) := by
  rw [exteriorWalk_iff] at hγ hδ ⊢
  intro k hk
  rw [SimpleGraph.Walk.getVert_append']
  split_ifs with h
  · exact hγ k h
  · rw [SimpleGraph.Walk.length_append] at hk
    exact hδ (k - γ.length) (by omega)

theorem exteriorWalk_copy (D : AccessDesign) (I : Run P p S) (o : Fin 2) (ty : TestType)
    (Sp : ℕ+) (v : Fin 2 → Fin (Sp : ℕ)) {x y x' y' : ℤ × ℤ} (γ : grid.Walk x y) (hx : x = x')
    (hy : y = y') (hγ : RealizedAccess.exteriorWalk D I o ty Sp v γ) :
    RealizedAccess.exteriorWalk D I o ty Sp v (γ.copy hx hy) := by
  subst hx
  subst hy
  exact hγ

theorem exteriorWalk_forwardPortion (D : AccessDesign) (I : Run P p S) (o : Fin 2) (ty : TestType)
    (Sp : ℕ+) (v : Fin 2 → Fin (Sp : ℕ)) (R : ParametrizedWalk) (i j : ℤ) (hij : i ≤ j)
    (h : ∀ m : ℤ, i ≤ m → m ≤ j → Avoids D I o ty Sp v (R.1.1 m)) :
    RealizedAccess.exteriorWalk D I o ty Sp v (Deterministic.Replacement.forwardPortion R i j hij) := by
  rw [exteriorWalk_iff]
  intro k hk
  rw [Deterministic.Replacement.forwardPortion_length] at hk
  rw [Deterministic.Replacement.forwardPortion_getVert _ _ _ _ _ hk]
  exact h _ (by omega) (by omega)

/-! ### Vertices avoiding every halo -/

theorem odd_far {h : ℝ} (hh : 0 ≤ h) (s : ℝ) (hs : s = 1 ∨ s = -1) (d : ℤ) :
    h ≤ |s * h - 2 * h * d| := by
  rcases hs with rfl | rfl
  · rcases le_or_gt d 0 with hd | hd
    · have : (d : ℝ) ≤ 0 := by exact_mod_cast hd
      rw [abs_of_nonneg (by nlinarith)]
      nlinarith
    · have : (1 : ℝ) ≤ d := by exact_mod_cast hd
      rw [abs_of_nonpos (by nlinarith)]
      nlinarith
  · rcases le_or_gt d (-1) with hd | hd
    · have : (d : ℝ) ≤ -1 := by exact_mod_cast hd
      rw [abs_of_nonneg (by nlinarith)]
      nlinarith
    · have : (0 : ℝ) ≤ d := by exact_mod_cast (show (0 : ℤ) ≤ d by omega)
      rw [abs_of_nonpos (by nlinarith)]
      nlinarith

/-- **A vertex near a corridor column** avoids every halo. -/
theorem avoids_col (D : AccessDesign) (I : Run P p S) (o : Fin 2) (ty : TestType) (Sp : ℕ+)
    (v : Fin 2 → Fin (Sp : ℕ)) (w : Site) (h : ℝ) (hSp : ((Sp : ℕ) : ℝ) = 2 * h)
    (hR : ((ty.box + D.margin + 2 : ℕ) : ℝ) + 4 ≤ h) (s : ℝ) (hs : s = 1 ∨ s = -1)
    {P : ℤ × ℤ} (hP : |cellCoord I o P 0 - (((siteVec (sparseSite Sp v w)).1 : ℝ) + s * h)| ≤ 2) :
    Avoids D I o ty Sp v P := by
  intro w'
  obtain ⟨e1, -⟩ := siteVec_sparse_rel Sp v w w'
  apply notMem_testCells_of_far
  left
  have hR0 : (0 : ℝ) ≤ ((ty.box + D.margin + 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hh : 0 ≤ h := by linarith
  have hfar := odd_far hh s hs (siteCoord w' 0 - siteCoord w 0)
  rw [e1, hSp]
  rw [abs_le] at hP
  push_cast at hR hR0
  rcases le_abs'.1 hfar with hc | hc
  · left
    push_cast at hc ⊢
    nlinarith
  · right
    push_cast at hc ⊢
    nlinarith

/-- **A vertex near a corridor row** avoids every halo. -/
theorem avoids_row (D : AccessDesign) (I : Run P p S) (o : Fin 2) (ty : TestType) (Sp : ℕ+)
    (v : Fin 2 → Fin (Sp : ℕ)) (w : Site) (h : ℝ) (hSp : ((Sp : ℕ) : ℝ) = 2 * h)
    (hR : ((ty.box + D.margin + 2 : ℕ) : ℝ) + 4 ≤ h) (s : ℝ) (hs : s = 1 ∨ s = -1)
    {P : ℤ × ℤ} (hP : |cellCoord I o P 1 - (((siteVec (sparseSite Sp v w)).2 : ℝ) + s * h)| ≤ 2) :
    Avoids D I o ty Sp v P := by
  intro w'
  obtain ⟨-, e2⟩ := siteVec_sparse_rel Sp v w w'
  apply notMem_testCells_of_far
  right
  have hR0 : (0 : ℝ) ≤ ((ty.box + D.margin + 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hh : 0 ≤ h := by linarith
  have hfar := odd_far hh s hs (siteCoord w' 1 - siteCoord w 1)
  rw [e2, hSp]
  rw [abs_le] at hP
  push_cast at hR hR0
  rcases le_abs'.1 hfar with hc | hc
  · left
    push_cast at hc ⊢
    nlinarith
  · right
    push_cast at hc ⊢
    nlinarith

/-- **A vertex of the corridor cell below the halo band** avoids every halo. -/
theorem avoids_below (D : AccessDesign) (I : Run P p S) (o : Fin 2) (ty : TestType) (Sp : ℕ+)
    (v : Fin 2 → Fin (Sp : ℕ)) (w : Site) (h : ℝ) (hSp : ((Sp : ℕ) : ℝ) = 2 * h)
    (hR : ((ty.box + D.margin + 2 : ℕ) : ℝ) + 10 ≤ h) {P : ℤ × ℤ}
    (h0 : ((siteVec (sparseSite Sp v w)).1 : ℝ) - h - 6 ≤ cellCoord I o P 0 ∧
      cellCoord I o P 0 ≤ ((siteVec (sparseSite Sp v w)).1 : ℝ) + h - 10)
    (h1 : ((siteVec (sparseSite Sp v w)).2 : ℝ) - h - 6 ≤ cellCoord I o P 1 ∧
      cellCoord I o P 1 ≤ ((siteVec (sparseSite Sp v w)).2 : ℝ) + h - 10)
    (hlev : aH I o * (cellCoord I o P 0 - (siteVec (sparseSite Sp v w)).1) +
        bH I o * (cellCoord I o P 1 - (siteVec (sparseSite Sp v w)).2) <
      (ty.slabLow : ℝ) - ((D.margin : ℝ) + 4) * (aH I o + bH I o)) :
    Avoids D I o ty Sp v P := by
  intro w'
  obtain ⟨e1, e2⟩ := siteVec_sparse_rel Sp v w w'
  have hS : 0 ≤ ((Sp : ℕ) : ℝ) := Nat.cast_nonneg _
  have hR0 : (0 : ℝ) ≤ ((ty.box + D.margin + 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  rcases lt_trichotomy (siteCoord w' 0 - siteCoord w 0) 0 with d0 | d0 | d0
  · have d0' : (((siteCoord w' 0 - siteCoord w 0 : ℤ)) : ℝ) ≤ -1 := by
      exact_mod_cast Int.le_sub_one_of_lt d0
    apply notMem_testCells_of_far
    left; right
    rw [e1]
    nlinarith
  · rcases lt_trichotomy (siteCoord w' 1 - siteCoord w 1) 0 with d1 | d1 | d1
    · have d1' : (((siteCoord w' 1 - siteCoord w 1 : ℤ)) : ℝ) ≤ -1 := by
        exact_mod_cast Int.le_sub_one_of_lt d1
      apply notMem_testCells_of_far
      right; right
      rw [e2]
      nlinarith
    · apply notMem_testCells_of_level_lt
      rw [e1, e2, d0, d1]
      push_cast
      simp only [mul_zero, add_zero]
      linarith
    · have d1' : (1 : ℝ) ≤ (((siteCoord w' 1 - siteCoord w 1 : ℤ)) : ℝ) := by exact_mod_cast d1
      apply notMem_testCells_of_far
      right; left
      rw [e2]
      nlinarith
  · have d0' : (1 : ℝ) ≤ (((siteCoord w' 0 - siteCoord w 0 : ℤ)) : ℝ) := by exact_mod_cast d0
    apply notMem_testCells_of_far
    left; left
    rw [e1]
    nlinarith

/-- **A vertex of the corridor cell above the halo band** avoids every halo. -/
theorem avoids_above (D : AccessDesign) (I : Run P p S) (o : Fin 2) (ty : TestType) (Sp : ℕ+)
    (v : Fin 2 → Fin (Sp : ℕ)) (w : Site) (h : ℝ) (hSp : ((Sp : ℕ) : ℝ) = 2 * h)
    (hR : ((ty.box + D.margin + 2 : ℕ) : ℝ) + 10 ≤ h) {P : ℤ × ℤ}
    (h0 : ((siteVec (sparseSite Sp v w)).1 : ℝ) - h + 10 ≤ cellCoord I o P 0 ∧
      cellCoord I o P 0 ≤ ((siteVec (sparseSite Sp v w)).1 : ℝ) + h + 6)
    (h1 : ((siteVec (sparseSite Sp v w)).2 : ℝ) - h + 10 ≤ cellCoord I o P 1 ∧
      cellCoord I o P 1 ≤ ((siteVec (sparseSite Sp v w)).2 : ℝ) + h + 6)
    (hlev : (ty.slabHigh : ℝ) + ((D.margin : ℝ) + 5) * (aH I o + bH I o) ≤
      aH I o * (cellCoord I o P 0 - (siteVec (sparseSite Sp v w)).1) +
        bH I o * (cellCoord I o P 1 - (siteVec (sparseSite Sp v w)).2)) :
    Avoids D I o ty Sp v P := by
  intro w'
  obtain ⟨e1, e2⟩ := siteVec_sparse_rel Sp v w w'
  have hS : 0 ≤ ((Sp : ℕ) : ℝ) := Nat.cast_nonneg _
  have hR0 : (0 : ℝ) ≤ ((ty.box + D.margin + 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  rcases lt_trichotomy (siteCoord w' 0 - siteCoord w 0) 0 with d0 | d0 | d0
  · have d0' : (((siteCoord w' 0 - siteCoord w 0 : ℤ)) : ℝ) ≤ -1 := by
      exact_mod_cast Int.le_sub_one_of_lt d0
    apply notMem_testCells_of_far
    left; right
    rw [e1]
    nlinarith
  · rcases lt_trichotomy (siteCoord w' 1 - siteCoord w 1) 0 with d1 | d1 | d1
    · have d1' : (((siteCoord w' 1 - siteCoord w 1 : ℤ)) : ℝ) ≤ -1 := by
        exact_mod_cast Int.le_sub_one_of_lt d1
      apply notMem_testCells_of_far
      right; right
      rw [e2]
      nlinarith
    · apply notMem_testCells_of_level_gt
      rw [e1, e2, d0, d1]
      push_cast
      simp only [mul_zero, add_zero]
      linarith
    · have d1' : (1 : ℝ) ≤ (((siteCoord w' 1 - siteCoord w 1 : ℤ)) : ℝ) := by exact_mod_cast d1
      apply notMem_testCells_of_far
      right; left
      rw [e2]
      nlinarith
  · have d0' : (1 : ℝ) ≤ (((siteCoord w' 0 - siteCoord w 0 : ℤ)) : ℝ) := by exact_mod_cast d0
    apply notMem_testCells_of_far
    left; left
    rw [e1]
    nlinarith

/-! ### Two-piece routes -/

/-- **A route made of two forward road portions** meeting at a common vertex: an exterior walk
when every vertex avoids every halo, with the corrected cost of its two portions. -/
theorem two_piece_route (D : AccessDesign) (I : Run P p S) (o : Fin 2) (ty : TestType) (Sp : ℕ+)
    (v : Fin 2 → Fin (Sp : ℕ)) (env : Config) (R₁ R₂ : ParametrizedWalk) {x y : ℤ × ℤ}
    (i₁ j₁ i₂ j₂ : ℤ) (h₁ : i₁ ≤ j₁) (h₂ : i₂ ≤ j₂) (hx : R₁.1.1 i₁ = x)
    (hm : R₂.1.1 i₂ = R₁.1.1 j₁) (hy : R₂.1.1 j₂ = y)
    (hav₁ : ∀ m : ℤ, i₁ ≤ m → m ≤ j₁ → Avoids D I o ty Sp v (R₁.1.1 m))
    (hav₂ : ∀ m : ℤ, i₂ ≤ m → m ≤ j₂ → Avoids D I o ty Sp v (R₂.1.1 m)) (gx g₁ gy : ℝ) :
    ∃ γ : grid.Walk x y, RealizedAccess.exteriorWalk D I o ty Sp v γ ∧
      Deterministic.Replacement.correctedPathCost I.f.h env γ gx gy =
        (P2.rawOccurrenceCost I.f.h env R₁ i₁ j₁ - g₁ + gx) +
          (P2.rawOccurrenceCost I.f.h env R₂ i₂ j₂ - gy + g₁) := by
  refine ⟨((Deterministic.Replacement.forwardPortion R₁ i₁ j₁ h₁).copy hx rfl).append
    ((Deterministic.Replacement.forwardPortion R₂ i₂ j₂ h₂).copy hm hy), ?_, ?_⟩
  · exact exteriorWalk_append D I o ty Sp v _ _
      (exteriorWalk_copy D I o ty Sp v _ _ _
        (exteriorWalk_forwardPortion D I o ty Sp v R₁ i₁ j₁ h₁ hav₁))
      (exteriorWalk_copy D I o ty Sp v _ _ _
        (exteriorWalk_forwardPortion D I o ty Sp v R₂ i₂ j₂ h₂ hav₂))
  · rw [Deterministic.Replacement.correctedPathCost_append _ _ _ _ gx g₁ gy,
      Deterministic.Replacement.correctedPathCost_copy, Deterministic.Replacement.correctedPathCost_copy,
      Deterministic.Replacement.corrected_forwardPortion,
      Deterministic.Replacement.corrected_forwardPortion]

/-! ### Clocks at cut parameters under tracking -/

theorem floor_cut_clock (R : ParametrizedWalk) (hstep : ∀ q : ℤ, R.1.2 ((q + 1 : ℤ) : ℝ) - R.1.2 q ≤ 1 / 40)
    (t : ℝ) : t - 1 / 40 ≤ R.1.2 (⌊cutParameter R t⌋ : ℝ) ∧ R.1.2 (⌊cutParameter R t⌋ : ℝ) ≤ t := by
  refine ⟨?_, PilotCorridors.clock_floor_cutParameter_le R t⟩
  set q := ⌊cutParameter R t⌋ with hq
  have hge : t ≤ R.1.2 ((q + 1 : ℤ) : ℝ) := by
    have hc := P1.clock_cutParameter R t
    have hm : R.1.2 (cutParameter R t) ≤ R.1.2 ((q + 1 : ℤ) : ℝ) := by
      apply P1.clock_monotone R
      push_cast
      exact (Int.lt_floor_add_one _).le
    linarith
  have := hstep q
  linarith

theorem ceil_cut_clock (R : ParametrizedWalk) (hstep : ∀ q : ℤ, R.1.2 ((q + 1 : ℤ) : ℝ) - R.1.2 q ≤ 1 / 40)
    (t : ℝ) : t ≤ R.1.2 (⌈cutParameter R t⌉ : ℝ) ∧ R.1.2 (⌈cutParameter R t⌉ : ℝ) ≤ t + 1 / 40 := by
  refine ⟨PilotCorridors.le_clock_ceil_cutParameter R t, ?_⟩
  set q := ⌈cutParameter R t⌉ with hq
  have hle : R.1.2 ((q - 1 : ℤ) : ℝ) ≤ t := by
    have hc := P1.clock_cutParameter R t
    have hm : R.1.2 ((q - 1 : ℤ) : ℝ) ≤ R.1.2 (cutParameter R t) := by
      apply P1.clock_monotone R
      have := Int.ceil_lt_add_one (cutParameter R t)
      push_cast
      linarith
    linarith
  have := hstep (q - 1)
  rw [show q - 1 + 1 = q by ring] at this
  linarith

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCorridors3
