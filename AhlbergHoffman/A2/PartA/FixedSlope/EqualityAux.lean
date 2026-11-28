/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.FixedSlope.BasicAux
public import AhlbergHoffman.A2.PartA.FixedSlope.BirkhoffAux
public import AhlbergHoffman.A2.PartA.FixedSlope.RaysAux
public import AhlbergHoffman.A2.PartA.FixedSlope.EqualityAuxSetup
public import AhlbergHoffman.A2.PartA.FixedSlope.EqualityAuxNoWitness
public import AhlbergHoffman.A2.PartA.FixedSlope.EqualityAuxFinal
public import AhlbergHoffman.A2.PartA.Obligations.Families
public import AhlbergHoffman.A2.PartA.CocycleShapeAux
public import AhlbergHoffman.A2.PartA.FamilyBusemannAux
public import AhlbergHoffman.A2.PartA.CyclicOrderAux

/-!
# Fixed-slope uniqueness: boundary equality for restricted rays

The restricted reference cocycle of the canonical rays
and the cocycle of any linear candidate have equal adjacent boundary increments. Otherwise a
measurable choice of translated discrepancy witnesses gives an array contradicting the
recurrence estimate; the translated witnesses are comparable and have Cesàro mean zero.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.A2.PartA

local notation "Z2" => (ℤ × ℤ)

theorem ae_fixed_restricted_boundary_eq
    (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    {G : Config → Z2 → ℕ → Z2} {r : Plane →L[ℝ] ℝ}
    (hG : IsCanonicalFamily P G r) (n : Z2) (hn : n ∈ eightNormals)
    (hpos : ∀ u ∈ contactArc μ r, 0 < (n.1 : ℝ) * u 0 + (n.2 : ℝ) * u 1)
    (a : Z2) (p : ℤ → fixedHalfPlane n a) (hp : fixedBoundaryParam n a p) :
    ∀ᵐ ω ∂P, ∀ g : ℕ → fixedHalfPlane n a,
      IsRay ω (fixedUnderlying g) → BusemannLinearTo ω (fixedUnderlying g) r →
      ∀ Bg : fixedHalfPlane n a → fixedHalfPlane n a → ℝ,
        fixedRestrictedLimits ω (fixedHalfPlane n a) g Bg →
        ∀ h : ℕ → fixedHalfPlane n a, fixedRestrictedRay ω (fixedHalfPlane n a) h →
          Coalesce (fixedUnderlying h) (G ω 0) →
          ∀ Bh : fixedHalfPlane n a → fixedHalfPlane n a → ℝ,
            fixedRestrictedLimits ω (fixedHalfPlane n a) h Bh →
            ∀ i j : ℤ, Bg (p i) (p j) = Bh (p i) (p j) := by
  classical
  have hsupp : IsSupporting μ r := isSupporting_of_isCanonicalFamily P hP μ hμ hG
  obtain ⟨κ, hκ, hgap⟩ := eq_fixed_gap μ r hsupp n hn hpos
  have hmetric : ∀ᵐ ω ∂P, IsMetricConfig ω := AhlbergHoffman.A2.ae_isMetricConfig P hP
  have hties : ∀ᵐ ω ∂P, fixedNoTies ω := by
    filter_upwards [AhlbergHoffman.A2.ae_walkCost_ne_of_hasNoTies hP.noTies] with ω hω
    intro x y q r' hq hr' heq
    by_contra hne
    exact hω x y q r' hq hr' hne heq
  have hshape : ∀ᵐ ω ∂P, R418.UniformShape μ ω := ae_uniformShape_of_assumptionA2 P hP hμ
  have hfwd := eq_ae_fixed_forward P hP μ hμ r n hpos
  have hlinG : ∀ᵐ ω ∂P, ∀ x, BusemannLinearTo ω (G ω x) r := ae_busemannLinearTo_all_roots hG
  have hforward : ∀ᵐ ω ∂P, ∀ x : Z2,
      Tendsto (fun k => normalCoord n (G ω x k)) atTop atTop := by
    filter_upwards [hfwd, hG.1.2.1, hlinG] with ω h1 h2 h3 x
    exact h1 x (G ω x) (h2 x) (h3 x)
  obtain ⟨R, B, hRm, hBm, hBcov, hRev⟩ :=
    exists_fixed_restricted_canonical_rays P hP hG.1 n hn a p hp hforward
  obtain ⟨-, m, hm, hbirk⟩ := fixed_restricted_birkhoff P hP n hn a p hp
  have hS : ∀ᵐ ω ∂P, ∃ m' : ℝ, Tendsto (fun j : ℤ =>
      (fixedBoundarySum (fun k =>
        (fixedRestrictedTime ω (fixedHalfPlane n a) (p k) (p (k + 1))).toReal) j - m' * j) /
        |(j : ℝ)|) cofinite (𝓝 0) := by
    filter_upwards [hbirk] with ω h
    exact ⟨m ω, h.2.1⟩
  have hG0 : ∀ᵐ ω ∂P, G ω 0 ∈ rays ω (G ω 0 0) ∧ BusemannLinearTo ω (G ω 0) r := by
    filter_upwards [hG.1.2.1, hlinG] with ω h1 h2
    exact ⟨⟨rfl, (h1 0).2⟩, h2 0⟩
  have hRef : ∀ᵐ ω ∂P, ∃ R0 : ℕ → fixedHalfPlane n a,
      fixedRestrictedRay ω (fixedHalfPlane n a) R0 ∧
      Coalesce (fixedUnderlying R0) (G ω 0) ∧
      fixedRestrictedLimits ω (fixedHalfPlane n a) R0 (B ω) := by
    filter_upwards [hRev] with ω h
    exact ⟨R ω 0, (h 0).2.1, (h 0).2.2.1, (h 0).2.2.2.2.1⟩
  have hnow : ∀ σ ε : ℝ, (σ = 1 ∨ σ = -1) → 0 < ε →
      ∀ᵐ ω ∂P, ¬ ∃ y, (ω, y) ∈ fixedWitnessRelation n a p r B σ ε :=
    fun σ ε hσ hε => fixed_no_witness P hP μ r hsupp n hn hpos κ hκ hgap a p hp G B hBm hBcov
      hmetric hties hshape hS hfwd hG0 hRef σ ε hσ hε
  have hmpshift : ∀ z : Z2, MeasurePreserving (latticeShift z) P P := hP.ergodic.1
  have hno : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ∀ᵐ ω ∂P, ∀ (k : ℤ) (q : ℚ), 0 < q →
      ¬ ∃ y, (latticeShift (k • fixedTau n) ω, y) ∈ fixedWitnessRelation n a p r B σ (q : ℝ) := by
    intro σ hσ
    rw [ae_all_iff]
    intro k
    rw [ae_all_iff]
    intro q
    by_cases hq : 0 < q
    · have := (hmpshift (k • fixedTau n)).quasiMeasurePreserving.ae
        (hnow σ (q : ℝ) hσ (by exact_mod_cast hq))
      filter_upwards [this] with ω hω _ using hω
    · exact Eventually.of_forall (fun ω h => absurd h hq)
  have hCovAll := fixed_B_cov_zpow hmpshift n a p hBcov
  filter_upwards [hmetric, hties, hCovAll, hRef, hno 1 (Or.inl rfl), hno (-1) (Or.inr rfl)]
    with ω hω hti hCov hRefω hn1 hnm
  intro g hg hlinear Bg hBg h hh hc Bh hBh i j
  obtain ⟨R0, hR0, hcR0, hBref⟩ := hRefω
  have hBh_eq : Bh = B ω :=
    (fixedRestrictedLimits_eq_of_coalesce hBref hBh
      (coalesce_trans hcR0 (coalesce_symmetric hc))).symm
  have key : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      (∀ (k : ℤ) (q : ℚ), 0 < q → ¬ ∃ y, (latticeShift (k • fixedTau n) ω, y) ∈
        fixedWitnessRelation n a p r B σ (q : ℝ)) →
      ∀ k : ℤ, σ * (Bg (p k) (p (k + 1)) - B ω (p k) (p (k + 1))) ≤ 0 := by
    intro σ hσ hnoσ k
    by_contra hcon0
    have hcon := not_le.mp hcon0
    obtain ⟨q, hq0, hq1⟩ := exists_rat_btwn hcon
    have hqpos : 0 < q := by exact_mod_cast hq0
    exact hnoσ k q hqpos (fixed_translate_witness n a p hp r B ω hCov g Bg hg hlinear hBg k σ q
      hq1)
  have hadj : ∀ k : ℤ, Bg (p k) (p (k + 1)) = B ω (p k) (p (k + 1)) := by
    intro k
    have h1 := key 1 (Or.inl rfl) hn1 k
    have h2 := key (-1) (Or.inr rfl) hnm k
    linarith
  rw [hBh_eq]
  exact fixed_eq_of_adjacent hBg hBref p hadj i j

end AhlbergHoffman.A2.PartA
