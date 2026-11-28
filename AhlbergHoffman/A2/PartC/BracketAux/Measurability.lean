/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.Barrier.Measurable
public import AhlbergHoffman.A2.Shape.Basic
public import AhlbergHoffman.A2.PartC.WedgeAux.Cone
public import AhlbergHoffman.A2.PartC.BracketAux.Geometry

/-! # Measurable tests for shifted wedge tails -/

@[expose] public section

open Set MeasureTheory Filter
open scoped ENNReal Topology

namespace AhlbergHoffman.A2.PartC

/-- The finite-walk test for membership in the region between two rooted rays. -/
abbrev bracketWedgeTest (a b : Config → ℕ → ℤ × ℤ) (z : ℤ × ℤ) : Set Config :=
  Barrier.wedgeByWalkEvent a b z

/-- A countable description of the assertion that all sufficiently distant points in a wedge
have directions in a fixed open angular region. -/
def bracketWedgeTailEvent (a b : Config → ℕ → ℤ × ℤ) (N : Set Plane) (R : ℝ) : Set Config :=
  {ω | ∀ z : ℤ × ℤ, R < ‖toPlane z‖ →
    ω ∈ bracketWedgeTest a b z → unitDir z ∈ N}

theorem measurableSet_bracketWedgeTailEvent {a b : Config → ℕ → ℤ × ℤ}
    (ha : ∀ i, Measurable fun ω => a ω i) (hb : ∀ i, Measurable fun ω => b ω i)
    (N : Set Plane) (R : ℝ) : MeasurableSet (bracketWedgeTailEvent a b N R) := by
  rw [show bracketWedgeTailEvent a b N R =
      ⋂ z : ℤ × ℤ, {ω | R < ‖toPlane z‖ →
        ω ∈ bracketWedgeTest a b z → unitDir z ∈ N} by
    ext ω
    simp only [bracketWedgeTailEvent, mem_ofPred_eq, mem_iInter]]
  exact MeasurableSet.iInter fun z => by
    by_cases hR : R < ‖toPlane z‖
    · by_cases hdir : unitDir z ∈ N
      · simp [hR, hdir]
      · have hset : {ω : Config | ω ∉ Barrier.wedgeByWalkEvent a b z} =
            (Barrier.wedgeByWalkEvent a b z)ᶜ := by
          ext ω
          rfl
        simpa only [hR, hdir, true_implies, false_implies, bracketWedgeTest] using
          (hset ▸ (Barrier.measurableSet_wedgeByWalkEvent a b ha hb z).compl)
    · simp [hR]

/-- An angular region indexed by two rational endpoints around the fixed direction
`directionCircle (-a₀)`. -/
def bracketConeRegion (a₀ : Plane) (qr : ℚ × ℚ) : Set Plane :=
  InnerCone.angularRegion
    (InnerCone.circleArc (InnerCone.directionCircle (-a₀)) qr.1 qr.2)

/-- Rational angular regions that contain the prescribed arc and have the desired strict
normal-pairing bound. -/
def bracketConeCandidates (ξ : ℤ × ℤ) (A : Set Plane) (a₀ : Plane) (c : ℝ) :
    Set (ℚ × ℚ) :=
  {qr | A ⊆ bracketConeRegion a₀ qr ∧
    ∀ z ∈ bracketConeRegion a₀ qr, ‖z‖ = 1 → c < bracketPairing ξ z}

/-- The event that a chosen rational angular region gives a tail cone bound, for some region
in the fixed countable candidate family. -/
def bracketConeGoodSet (a b : Config → ℕ → ℤ × ℤ) (ξ : ℤ × ℤ) (A : Set Plane)
    (a₀ : Plane) (c : ℝ) (n : ℕ) : Set Config :=
  ⋃ qr : {qr : ℚ × ℚ // qr ∈ bracketConeCandidates ξ A a₀ c},
    bracketWedgeTailEvent a b (bracketConeRegion a₀ qr.val) n

theorem measurableSet_bracketConeGoodSet {a b : Config → ℕ → ℤ × ℤ}
    (ha : ∀ i, Measurable fun ω => a ω i) (hb : ∀ i, Measurable fun ω => b ω i)
    (ξ : ℤ × ℤ) (A : Set Plane) (a₀ : Plane) (c : ℝ) (n : ℕ) :
    MeasurableSet (bracketConeGoodSet a b ξ A a₀ c n) := by
  exact MeasurableSet.iUnion fun qr =>
    measurableSet_bracketWedgeTailEvent ha hb (bracketConeRegion a₀ qr.val) n

theorem bracketConeGoodSet_mono (a b : Config → ℕ → ℤ × ℤ) (ξ : ℤ × ℤ)
    (A : Set Plane) (a₀ : Plane) (c : ℝ) {n m : ℕ} (hnm : n ≤ m) :
    bracketConeGoodSet a b ξ A a₀ c n ⊆ bracketConeGoodSet a b ξ A a₀ c m := by
  intro ω hω
  rcases Set.mem_iUnion.mp hω with ⟨qr, hqr⟩
  refine Set.mem_iUnion.mpr ⟨qr, ?_⟩
  intro z hz hmem
  exact hqr z (lt_of_le_of_lt (by exact_mod_cast hnm) hz) hmem

theorem exists_pairing_of_mem_bracketConeGoodSet {ω : Config}
    {a b : Config → ℕ → ℤ × ℤ} {ξ : ℤ × ℤ} {A : Set Plane} {a₀ : Plane}
    {c : ℝ} {n : ℕ} {z : ℤ × ℤ}
    (hGood : ω ∈ bracketConeGoodSet a b ξ A a₀ c n)
    (hunit : ‖unitDir z‖ = 1)
    (hmem : ω ∈ bracketWedgeTest a b z)
    (hn : (n : ℝ) < ‖toPlane z‖) :
    ∃ qr : ℚ × ℚ, qr ∈ bracketConeCandidates ξ A a₀ c ∧
      c < bracketPairing ξ (unitDir z) := by
  rcases Set.mem_iUnion.mp hGood with ⟨qr, hqr⟩
  refine ⟨qr.val, qr.property, ?_⟩
  exact qr.property.2 (unitDir z) (hqr z hn hmem) hunit

theorem tendsto_measure_compl_bracketConeGoodSet (P : Measure Config)
    [IsProbabilityMeasure P] {a b : Config → ℕ → ℤ × ℤ}
    (ha : ∀ i, Measurable fun ω => a ω i) (hb : ∀ i, Measurable fun ω => b ω i)
    (ξ : ℤ × ℤ) (A : Set Plane) (a₀ : Plane) (c : ℝ)
    (hAE : ∀ᵐ ω ∂P, ∃ n, ω ∈ bracketConeGoodSet a b ξ A a₀ c n) :
    Tendsto (fun n => P (bracketConeGoodSet a b ξ A a₀ c n)ᶜ) atTop (𝓝 0) := by
  let bad : ℕ → Set Config := fun n => (bracketConeGoodSet a b ξ A a₀ c n)ᶜ
  have hanti : Antitone bad := by
    intro n m hnm ω hω
    change ω ∉ bracketConeGoodSet a b ξ A a₀ c m at hω
    change ω ∉ bracketConeGoodSet a b ξ A a₀ c n
    intro hn
    exact hω (bracketConeGoodSet_mono a b ξ A a₀ c hnm hn)
  have hnull : P (⋂ n, bad n) = 0 := by
    apply measure_mono_null
      (fun ω hω => ?_)
      (ae_iff.1 hAE)
    intro hgood
    obtain ⟨n, hn⟩ := hgood
    exact Set.mem_iInter.mp hω n hn
  have hlim := tendsto_measure_iInter_atTop (μ := P)
    (fun n => (measurableSet_bracketConeGoodSet ha hb ξ A a₀ c n).compl.nullMeasurableSet)
    hanti ⟨0, measure_ne_top _ _⟩
  rw [hnull] at hlim
  change Tendsto (P ∘ bad) atTop (𝓝 0) at hlim
  exact hlim

/-- The event that at least one passage time in a fixed finite set of displacements exceeds M. -/
def bracketLocalTimeBadEvent (K : Finset (ℤ × ℤ)) (M : ℝ) : Set Config :=
  ⋃ a : {a : ℤ × ℤ // a ∈ K}, {ω | M < (passageTime ω 0 a.val : ℝ)}

theorem measurableSet_bracketLocalTimeBadEvent (K : Finset (ℤ × ℤ)) (M : ℝ) :
    MeasurableSet (bracketLocalTimeBadEvent K M) := by
  exact MeasurableSet.iUnion fun a => measurableSet_lt measurable_const
    (Shape.measurable_passageTime_real 0 a.val)

theorem tendsto_measure_bracketLocalTimeBadEvent (P : Measure Config)
    [IsProbabilityMeasure P] (K : Finset (ℤ × ℤ)) (hK : K.Nonempty) :
    Tendsto (fun M : ℝ => P (bracketLocalTimeBadEvent K M)) atTop (𝓝 0) := by
  have hanti : Antitone (bracketLocalTimeBadEvent K) := by
    intro M M' hMM' ω hω
    rcases Set.mem_iUnion.mp hω with ⟨a, ha⟩
    exact Set.mem_iUnion.mpr ⟨a, lt_of_le_of_lt hMM' ha⟩
  have hempty : (⋂ M : ℝ, bracketLocalTimeBadEvent K M) = ∅ := by
    ext ω
    constructor
    · intro h
      obtain ⟨a, haK, hmax⟩ := K.exists_max_image
        (fun a => (passageTime ω 0 a : ℝ)) hK
      have hbad := Set.mem_iInter.mp h (passageTime ω 0 a : ℝ)
      rcases Set.mem_iUnion.mp hbad with ⟨b, hlt⟩
      exact (not_lt_of_ge (hmax b.1 b.property)) hlt
    · simp
  have hfin : ∃ M : ℝ, P (bracketLocalTimeBadEvent K M) ≠ ∞ :=
    ⟨0, measure_ne_top _ _⟩
  have hlim := tendsto_measure_iInter_atTop
    (fun M => (measurableSet_bracketLocalTimeBadEvent K M).nullMeasurableSet)
    hanti hfin
  have hnull : P (⋂ M : ℝ, bracketLocalTimeBadEvent K M) = 0 := by
    rw [hempty]
    simp
  rw [hnull] at hlim
  change Tendsto (P ∘ bracketLocalTimeBadEvent K) atTop (𝓝 0)
  exact hlim

/-- When the two rays coincide, the finite-walk test reduces to membership in their range. -/
theorem mem_bracketWedgeTest_iff_range {ω : Config} {a b : Config → ℕ → ℤ × ℤ}
    {z : ℤ × ℤ} (hω : IsMetricConfig ω) (hab : a ω = b ω) :
    ω ∈ bracketWedgeTest a b z ↔ z ∈ Set.range (a ω) := by
  constructor
  · rintro ⟨q, hq, hmem⟩
    rcases hmem with hmem | hmem | htree
    · exact hmem
    · simpa [hab] using hmem
    · rw [← hab] at htree
      change AhlbergHoffman.Planar.TreeSBtw (a ω) (walkExtension q) (a ω) at htree
      simp only [AhlbergHoffman.Planar.TreeSBtw] at htree
      rcases htree with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact (lt_irrefl _ (h₁.trans h₂)).elim
      · exact (lt_irrefl _ h₂).elim
      · exact (lt_irrefl _ h₁).elim
  · intro hz
    obtain ⟨q, hq, -⟩ := hω.2.2 0 z
    exact ⟨q, hq, Or.inl hz⟩

/-- On the rooted-ray domain, the finite-walk test agrees with the wedge, including
the degenerate case where both boundary rays coincide. -/
theorem mem_bracketWedgeTest_iff_wedge {ω : Config} {a b e : Config → ℕ → ℤ × ℤ}
    (hω : IsMetricConfig ω) (ha : a ω ∈ rays ω 0) (hb : b ω ∈ rays ω 0)
    (he : e ω ∈ rays ω 0) (hext : a ω = b ω ∨ EndsCCW (b ω) (e ω) (a ω))
    (z : ℤ × ℤ) :
    ω ∈ bracketWedgeTest a b z ↔
      z ∈ wedge (a ω) (b ω) (e ω) hω ha hb he hext := by
  by_cases hab : a ω = b ω
  · rw [wedge_of_eq hω ha hb he hext hab]
    exact mem_bracketWedgeTest_iff_range hω hab
  · have hends : EndsCCW (b ω) (e ω) (a ω) := hext.resolve_left hab
    exact Barrier.mem_wedgeByWalkEvent_iff hω ha hb he hends z

/-- A rooted ray whose limiting directions lie in an open set has a radial tail in that set. -/
theorem exists_radius_rayRange_direction {ω : Config} {g : ℕ → ℤ × ℤ}
    (hω : IsMetricConfig ω) (hg : g ∈ rays ω 0) (N : Set Plane) (hNo : IsOpen N)
    (hdir : dir g ⊆ N) :
    ∃ R : ℝ, ∀ z ∈ Set.range g, R < ‖toPlane z‖ → unitDir z ∈ N := by
  obtain ⟨δ, hδ, htail, hclose⟩ := ray_unitCluster_neighborhood hω hg N hNo hdir
  have htailN : ∀ᶠ n in atTop, unitDir (g n) ∈ N := by
    filter_upwards [htail] with n hn
    exact hclose ((Metric.thickening_subset_cthickening_of_le
      (by linarith : δ / 3 ≤ δ) _ ) hn)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 htailN
  let R : ℝ := ∑ n ∈ Finset.range n₀, ‖toPlane (g n)‖
  refine ⟨R, ?_⟩
  intro z hz hzR
  obtain ⟨n, rfl⟩ := hz
  by_cases hlt : n < n₀
  · have hle : ‖toPlane (g n)‖ ≤ R := by
      dsimp [R]
      exact Finset.single_le_sum (s := Finset.range n₀)
        (f := fun i => ‖toPlane (g i)‖)
        (fun i hi => norm_nonneg (toPlane (g i))) (Finset.mem_range.mpr hlt)
    linarith
  · exact hn₀ n (Nat.le_of_not_gt hlt)

end AhlbergHoffman.A2.PartC
