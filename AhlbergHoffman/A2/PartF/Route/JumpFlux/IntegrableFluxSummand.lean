/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.JumpFlux.IntegrableSites

/-!
# The `ρ`-summand of the truncated observable `g_K`

The summand of `g_K(ω')` at a slope `ρ`
is `1_{A_{H₀}(0)}(ω') 1_{(x₁)₁ ≤ K} ((B_{ρ+} - B_{ρ-})(0, x₁) ∧ K)`. At `ω' = θ_a ω` for a lattice point `a`
it is nonzero only if `a` is a site of `S(ρ; ω)`, and then it is bounded by the increment of
`B_{ρ+} - B_{ρ-}` from `a` to the next site `a'` (by covariance of the data and the description of the sites).
-/

@[expose] public section

open MeasureTheory Filter Set

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux

namespace JumpFluxAux

/-- The `ρ`-summand of `g_K(ω')`. -/
noncomputable def gKsummand (μ : PlaneNorm) (C : Canon) (J : Chart) (t₀ H₀ : ℝ) (O : OneSided)
    (X : Config → Slope → ℤ → Vertex) (K : ℕ) (ω' : Config) (ρ : Slope) : ℝ :=
  (heavyEventA μ C J t₀ H₀ 0).indicator (fun _ => (1 : ℝ)) ω' *
    (if (X ω' ρ 1).1 ≤ (K : ℤ) then
      min (O.Bp ρ ω' 0 (X ω' ρ 1) - O.Bm ρ ω' 0 (X ω' ρ 1)) (K : ℝ) else 0)

variable {P : Measure Config} {μ : PlaneNorm} {C : Canon} {J : Chart} {t₀ : ℝ} {O : OneSided}
  {X : Config → Slope → ℤ → Vertex}

/-- The summand of `g_K(θ_a ω)` at `ρ`: nonnegative, and when nonzero bounded by the increment from the
site `a` to the next site. -/
theorem gKsummand_props {H₀ : ℝ} (hH₀ : 1 ≤ H₀) (K : ℕ) (hK : 1 ≤ K) {ω : Config} {a : Vertex}
    (ha : a ∈ horizLattice H₀) {ρ : Slope} (hρ : ρ ∈ slopeSet P ∩ J.int μ)
    (hheavy : heavyBigeoSlopes μ J t₀ (latticeShift a ω) 0 = heavyBigeoSlopes μ J t₀ ω a)
    (hA : latticeShift a ω ∈ heavyEventA μ C J t₀ H₀ 0 ↔ ω ∈ heavyEventA μ C J t₀ H₀ a)
    (hcov : horizontalSet μ C J t₀ H₀ a ρ ω =
      (fun y : Vertex => y + a) '' horizontalSet μ C J t₀ H₀ 0 ρ (latticeShift a ω))
    (hsite : (latticeShift a ω, ρ) ∈ palmSpace μ C J t₀ H₀ →
      IsSiteEnumeration μ C J t₀ H₀ (latticeShift a ω) ρ (X (latticeShift a ω) ρ))
    (hB : ∀ y z : Vertex, O.Bp ρ (latticeShift a ω) y z = O.Bp ρ ω (y + a) (z + a) ∧
      O.Bm ρ (latticeShift a ω) y z = O.Bm ρ ω (y + a) (z + a))
    (hnn : ∀ H : ℝ, 1 ≤ H → ∀ x y : Vertex, y.2 = x.2 → (ell H : ℤ) ≤ y.1 - x.1 →
      coneHeight C J ω x ≤ (H : EReal) → coneHeight C J ω y ≤ (H : EReal) →
        0 ≤ O.Bp ρ ω x y - O.Bm ρ ω x y) :
    0 ≤ (heavyBigeoSlopes μ J t₀ (latticeShift a ω) 0).indicator
        (gKsummand μ C J t₀ H₀ O X K (latticeShift a ω)) ρ ∧
      ((heavyBigeoSlopes μ J t₀ (latticeShift a ω) 0).indicator
          (gKsummand μ C J t₀ H₀ O X K (latticeShift a ω)) ρ ≠ 0 →
        a ∈ horizontalSet μ C J t₀ H₀ 0 ρ ω ∧ ∃ a' ∈ horizontalSet μ C J t₀ H₀ 0 ρ ω, a.1 < a'.1 ∧
          a'.2 = a.2 ∧ a'.1 - a.1 ≤ K ∧
          (∀ y ∈ horizontalSet μ C J t₀ H₀ 0 ρ ω, a.1 < y.1 → a'.1 ≤ y.1) ∧
          (heavyBigeoSlopes μ J t₀ (latticeShift a ω) 0).indicator
            (gKsummand μ C J t₀ H₀ O X K (latticeShift a ω)) ρ ≤
              O.Bp ρ ω a a' - O.Bm ρ ω a a') := by
  classical
  set ω' := latticeShift a ω with hω'
  by_cases hne : (heavyBigeoSlopes μ J t₀ ω' 0).indicator
      (gKsummand μ C J t₀ H₀ O X K ω') ρ = 0
  · rw [hne]
    exact ⟨le_refl _, fun h => absurd rfl h⟩
  have hρH : ρ ∈ heavyBigeoSlopes μ J t₀ ω' 0 := by
    by_contra h
    exact hne (Set.indicator_of_notMem h _)
  rw [Set.indicator_of_mem hρH] at hne ⊢
  have hAω' : ω' ∈ heavyEventA μ C J t₀ H₀ 0 := by
    by_contra h
    apply hne
    simp only [gKsummand, Set.indicator_of_notMem h, zero_mul]
  have hSa : a ∈ horizontalSet μ C J t₀ H₀ 0 ρ ω :=
    ⟨by rw [sub_zero]; exact ha, hA.1 hAω', hheavy ▸ hρH⟩
  have hpalm : (ω', ρ) ∈ palmSpace μ C J t₀ H₀ := ⟨hρ.2, hAω', hρH⟩
  obtain ⟨ha'S, hlt, hx2, hmin⟩ := next_site_structure hSa hcov (hsite hpalm)
  set x : Vertex := X ω' ρ 1 with hx
  have hv : gKsummand μ C J t₀ H₀ O X K ω' ρ =
      if x.1 ≤ (K : ℤ) then min (O.Bp ρ ω' 0 x - O.Bm ρ ω' 0 x) (K : ℝ) else 0 := by
    simp only [gKsummand, Set.indicator_of_mem hAω', one_mul, hx]
  have hxK : x.1 ≤ (K : ℤ) := by
    by_contra h
    exact hne (by rw [hv, ite_eq_right h])
  rw [hv, ite_eq_left hxK] at hne ⊢
  have e1 : O.Bp ρ ω' 0 x - O.Bm ρ ω' 0 x = O.Bp ρ ω a (a + x) - O.Bm ρ ω a (a + x) := by
    rw [(hB 0 x).1, (hB 0 x).2, zero_add, add_comm x a]
  have hnn' : 0 ≤ O.Bp ρ ω a (a + x) - O.Bm ρ ω a (a + x) :=
    nonneg_increment_of_sites hnn hH₀ (horizontalSet μ C J t₀ H₀ 0 ρ ω)
      (fun y hy => mem_horizLattice_of_mem_horizontalSet hy)
      (fun y hy => coneHeight_le_of_mem_horizontalSet hy) hSa ha'S hlt
  rw [e1]
  refine ⟨le_min hnn' (by positivity), fun _ => ⟨hSa, a + x, ha'S, hlt, ?_, ?_, hmin, min_le_left _ _⟩⟩
  · simp only [Prod.snd_add, hx2, add_zero]
  · simp only [Prod.fst_add]
    simpa using hxK

end JumpFluxAux

end AhlbergHoffman.A2.PartF
