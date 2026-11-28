/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.LateAux.West.NoOvertake

/-!
# The angular step of the planar direction convexity

Deterministic core: three lattice rays `a, g, b` with the ends `E, a, g, b` in counterclockwise
order, all eventually outside an open west cone, have the property that if the direction sets of
`a` and `b` meet an angularly convex set `O`, so does that of `g` (from the no-overtaking lemma
and connectedness of `dir g`).
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartB

open AhlbergHoffman AhlbergHoffman.A2 AhlbergHoffman.A2.PartB.Late

/-- `angW` is continuous on unit directions outside an open west cone. -/
theorem continuousOn_angW (A : Plane ≃ₗᵢ[ℝ] Plane) {τ : ℝ} (hτ : 0 < τ) :
    ContinuousOn (angW A) {u : Plane | ‖u‖ = 1 ∧ ¬ InWestCone A τ u} := by
  have hc : ContinuousOn (fun u : Plane => Complex.arg (toC (A u)))
      {u : Plane | ‖u‖ = 1 ∧ ¬ InWestCone A τ u} := by
    intro u hu
    have hs := toC_mem_slit (A := A) hu.1 hτ hu.2
    exact ((Complex.continuousAt_arg hs).comp (f := fun u : Plane => toC (A u))
      (continuous_toC.comp A.continuous).continuousAt).continuousWithinAt
  exact hc.add continuousOn_const

/-- The angular step: if `dir a` and `dir b` meet the angularly convex set `O`, so does `dir g`. -/
theorem dir_meets_of_bracket {A : Plane ≃ₗᵢ[ℝ] Plane} (hdet : LinearMap.det A.toLinearMap = 1)
    {τ τ' : ℝ} (hτ : 0 < τ) (hττ' : τ < τ') {a g b E : ℕ → ℤ × ℤ}
    (ha : Planar.IsRay Planar.squareLattice a) (hg : Planar.IsRay Planar.squareLattice g)
    (hb : Planar.IsRay Planar.squareLattice b) (hE : Planar.IsRay Planar.squareLattice E)
    (hdag : ∃ K : ℕ, ∀ j k, K ≤ j → K ≤ k → a j ≠ g k)
    (hdgb : ∃ K : ℕ, ∀ j k, K ≤ j → K ≤ k → g j ≠ b k)
    (hEc : ∀ᶠ k in atTop, InWestCone A τ (toPlane (E k)))
    (hac : ∀ᶠ k in atTop, ¬ InWestCone A τ' (toPlane (a k)))
    (hgc : ∀ᶠ k in atTop, ¬ InWestCone A τ' (toPlane (g k)))
    (hbc : ∀ᶠ k in atTop, ¬ InWestCone A τ' (toPlane (b k)))
    (h1 : EndsCCW E a g) (h2 : EndsCCW E g b)
    (hne : (dir g).Nonempty) (hcpt : IsCompact (dir g)) (hcon : IsConnected (dir g))
    {O : Set Plane}
    (hO : ∀ u ∈ O, ‖u‖ = 1 → ∀ w ∈ O, ‖w‖ = 1 → ∀ v : Plane, ‖v‖ = 1 → ¬ InWestCone A τ' v →
      angW A u ≤ angW A v → angW A v ≤ angW A w → v ∈ O)
    (hao : (dir a ∩ O).Nonempty) (hbo : (dir b ∩ O).Nonempty) : (dir g ∩ O).Nonempty := by
  obtain ⟨pa, hpa, hpaO⟩ := hao
  obtain ⟨pb, hpb, hpbO⟩ := hbo
  have hS : angW A pa ≤ sSup (angW A '' dir g) := no_overtake hdet hτ hττ' ha hg hE hdag hEc hac hgc h1 pa hpa
  have hI : sInf (angW A '' dir g) ≤ angW A pb :=
    no_overtake_mirror hdet hτ hττ' hg hb hE hdgb hEc hgc hbc h2 pb hpb
  have hτ'0 : 0 < τ' := hτ.trans hττ'
  have hsub : dir g ⊆ {u : Plane | ‖u‖ = 1 ∧ ¬ InWestCone A τ' u} :=
    fun u hu => ⟨hu.1, dir_not_cone A hgc hu⟩
  have hcont := (continuousOn_angW A hτ'0).mono hsub
  have himc : IsCompact (angW A '' dir g) := hcpt.image_of_continuousOn hcont
  have himcon : IsConnected (angW A '' dir g) := hcon.image _ hcont
  have hne' := hne.image (angW A)
  have hIm : sInf (angW A '' dir g) ∈ angW A '' dir g := himc.sInf_mem hne'
  have hSm : sSup (angW A '' dir g) ∈ angW A '' dir g := himc.sSup_mem hne'
  have hicc : Icc (sInf (angW A '' dir g)) (sSup (angW A '' dir g)) ⊆ angW A '' dir g :=
    himcon.isPreconnected.Icc_subset hIm hSm
  have hle : sInf (angW A '' dir g) ≤ sSup (angW A '' dir g) := csInf_le_csSup hne'
    himc.bddBelow himc.bddAbove
  -- a target value `t` in `[lo, hi] ∩ [inf, sup]`
  have key : ∃ t, sInf (angW A '' dir g) ≤ t ∧ t ≤ sSup (angW A '' dir g) ∧
      min (angW A pa) (angW A pb) ≤ t ∧ t ≤ max (angW A pa) (angW A pb) := by
    rcases le_total (angW A pa) (angW A pb) with h | h
    · refine ⟨max (sInf (angW A '' dir g)) (angW A pa), le_max_left _ _, ?_, ?_, ?_⟩
      · exact max_le hle hS
      · rw [min_eq_left h]; exact le_max_right _ _
      · rw [max_eq_right h]; exact max_le hI h
    · refine ⟨angW A pb, hI, h.trans hS, ?_, ?_⟩
      · rw [min_eq_right h]
      · rw [max_eq_left h]; exact h
  obtain ⟨t, h1t, h2t, h3t, h4t⟩ := key
  obtain ⟨v, hv, hvt⟩ := hicc ⟨h1t, h2t⟩
  refine ⟨v, hv, ?_⟩
  rcases le_total (angW A pa) (angW A pb) with h | h
  · rw [min_eq_left h] at h3t
    rw [max_eq_right h] at h4t
    exact hO pa hpaO hpa.1 pb hpbO hpb.1 v hv.1 (dir_not_cone A hgc hv) (hvt ▸ h3t) (hvt ▸ h4t)
  · rw [min_eq_right h] at h3t
    rw [max_eq_left h] at h4t
    exact hO pb hpbO hpb.1 pa hpaO hpa.1 v hv.1 (dir_not_cone A hgc hv) (hvt ▸ h3t) (hvt ▸ h4t)

end AhlbergHoffman.A2.PartB
