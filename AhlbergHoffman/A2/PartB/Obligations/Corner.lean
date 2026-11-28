/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.Surface.SlopeSet
public import AhlbergHoffman.A2.Surface.IsGap
public import AhlbergHoffman.A2.PartA.Obligations.Families
public import AhlbergHoffman.A2.PartA.Obligations.Compare
public import AhlbergHoffman.A2.PartA.Obligations.References
public import AhlbergHoffman.A2.PartA.Obligations.Retained
public import AhlbergHoffman.A2.PartA.Obligations.RayBasics
public import AhlbergHoffman.A2.PartB.EnvelopeAux
public import AhlbergHoffman.A2.PartB.CornerAux
public import AhlbergHoffman.A2.PartB.CornerAux.Endpoint
public import AhlbergHoffman.A2.PartB.EnvelopeAuxB11
public import AhlbergHoffman.A2.PartB.EnvelopeAuxB11Core
public import AhlbergHoffman.A2.PartB.Obligations.GapSet
public import AhlbergHoffman.A2.PartB.ProfileAux
public import AhlbergHoffman.A2.PartB.CornerFlux.Assembly
public import AhlbergHoffman.A2.PartB.CornerFlux.Separation
public import AhlbergHoffman.A2.PartA.Obligations.Variation
public import AhlbergHoffman.A2.Shape.Roots
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.R418.Rayb.Busemann
public import AhlbergHoffman.R418.Trap.Compact

/-!
# Endpoint envelope, corner direction and profiles

The envelope lemma, the corner direction proposition and the profile corollary. The proof of the corner direction proposition has these steps: the countable
selected set of ends, endpoint limits, variation on shrinking intervals, the variation parametrization,
interior tight rays of the interpolating cocycles `b_t`, derivative profiles and their integrals, the
invariant measure `Λ`, level curves and their occurrences, the measure-preserving successor, the flux
identity, and the conclusion. One component `J = (a, b)`; interior rays as in `GapSet.lean`.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartB

/-- **Segment estimate**: under A2, for every `R`, almost surely
the Busemann functions of all interior rays of `𝒪_J` satisfy, uniformly over `x, y ∈ K_{Rn}`,
`dist(B_g(x, y), [a(y − x), b(y − x)]) = o(n)`. -/
theorem ae_gap_segment (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Ga Gb : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b) (R : ℝ) :
    ∀ᵐ ω ∂P, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ x₀ : ℤ × ℤ, ∀ g ∈ rays ω x₀,
      EndsCCW (Ga ω x₀) g (Gb ω x₀) → ∀ B : ℤ × ℤ → ℤ × ℤ → ℝ, IsBusemann ω g B →
        ∀ x y : ℤ × ℤ, (|(x.1 : ℝ)| ≤ R * n ∧ |(x.2 : ℝ)| ≤ R * n) →
          (|(y.1 : ℝ)| ≤ R * n ∧ |(y.2 : ℝ)| ≤ R * n) →
            min (a (toPlane (y - x))) (b (toPlane (y - x))) - ε * n ≤ B x y ∧
              B x y ≤ max (a (toPlane (y - x))) (b (toPlane (y - x))) + ε * n := by
  exact ae_gap_segment_core P hP (fun h₁ h₂ h₃ => PartA.ae_endsCCW_iff_slopeCCW P hP h₁ h₂ h₃)
    (fun μ hμ p hp => PartA.extremePoints_supportSet_subset_slopeSet P hP μ hμ p hp)
    (fun μ hμ _ _ hG => PartA.isSupporting_of_isCanonicalFamily P hP μ hμ hG)
    (fun {_} hω S h hh B hB {a b} ha hb hout {g} hg hbt {Bg} hBg x y =>
      PartA.busemann_between_le hω S h hh B hB ha hb hout hg hbt hBg x y) hab hGa hGb R

/-- **Directions of interior rays** (`K_J ⊆ S_a ∪ S_b`): under A2, almost surely every interior
ray of `𝒪_J` has its directions in `S_a ∪ S_b`. -/
theorem ae_gap_dir_subset (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b)
    {Ga Gb : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b) :
    ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, EndsCCW (Ga ω x) g (Gb ω x) →
      dir g ⊆ contactArc μ a ∪ contactArc μ b := by
  exact ae_gap_dir_subset_core P hP
    (fun μ hμ _ _ hG => PartA.isSupporting_of_isCanonicalFamily P hP μ hμ hG) μ hμ hGa hGb
    (ae_gap_segment P hP hab hGa hGb (2 : ℝ))

/-- **Endpoint limits**: under A2, almost surely, along interior rays from
one root converging in finite prefixes to `G_a(x₀)` (to `G_b(x₀)`), every Busemann value `B_{g_n}(x, y)`
converges to that of `G_a` (of `G_b`). -/
theorem ae_gap_busemann_tendsto (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Ga Gb : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b) :
    ∀ᵐ ω ∂P, ∀ (x₀ : ℤ × ℤ) (gs : ℕ → ℕ → ℤ × ℤ) (Bs : ℕ → ℤ × ℤ → ℤ × ℤ → ℝ)
      (Ba Bb : ℤ × ℤ → ℤ × ℤ → ℝ),
      (∀ n, gs n ∈ rays ω x₀ ∧ EndsCCW (Ga ω x₀) (gs n) (Gb ω x₀)) →
      (∀ n, IsBusemann ω (gs n) (Bs n)) → IsBusemann ω (Ga ω x₀) Ba → IsBusemann ω (Gb ω x₀) Bb →
      (Tendsto gs atTop (𝓝 (Ga ω x₀)) → ∀ x y, Tendsto (fun n => Bs n x y) atTop (𝓝 (Ba x y))) ∧
      (Tendsto gs atTop (𝓝 (Gb ω x₀)) → ∀ x y, Tendsto (fun n => Bs n x y) atTop (𝓝 (Bb x y))) := by
  have hmetric := A2.ae_isMetricConfig P hP
  have happroach := ae_gap_approach P hP hab hGa hGb
  have hcofinal := ae_gap_cofinal P hP hab hGa hGb
  have hGaRays := hGa.1.2.1
  have hGaCoal := hGa.1.2.2.2
  have hGbRays := hGb.1.2.1
  have hGbCoal := hGb.1.2.2.2
  filter_upwards [hmetric, happroach, hcofinal, hGaRays, hGaCoal, hGbRays, hGbCoal]
    with ω hω happroach hcofinal hGaRays hGaCoal hGbRays hGbCoal
  intro x₀ gs Bs Ba Bb hgs hBs hBa hBb
  have hnonempty : ∃ x g, g ∈ rays ω x ∧ EndsCCW (Ga ω x) g (Gb ω x) :=
    ⟨x₀, gs 0, (hgs 0).1, (hgs 0).2⟩
  constructor
  · intro hlimA
    have hBa0 : IsBusemann ω (Ga ω 0) Ba :=
      R418.IsBusemann.of_coalesce hBa (hGaCoal x₀ 0)
    have hfamilyA := AhlbergHoffman.A2.PartA.coalescing_family_busemann
      hω hGaRays hGaCoal hBa0
    have hcalA : ∀ z, ∀ᶠ n in atTop,
        Bs n z (Ga ω z 1) = (passageTime ω z (Ga ω z 1) : ℝ) := by
      intro z
      obtain ⟨g₀, hg₀, hends₀, -⟩ := (happroach hnonempty z 0).1
      have hcut : ∃ m : ℕ, ¬ AgreeUpTo (Ga ω z) (Gb ω z) m := by
        by_contra hnone
        push Not at hnone
        apply hends₀.left_ne_right
        funext i
        exact hnone i i le_rfl
      obtain ⟨m, hcut⟩ := hcut
      have hmpos : 1 ≤ m := by
        by_contra hm
        have hm0 : m = 0 := by omega
        subst m
        apply hcut
        intro i hi
        have hi0 : i = 0 := by omega
        subst i
        exact (hGaRays z).1.trans (hGbRays z).1.symm
      obtain ⟨gA, hgA, hendsA, hagreeA⟩ := (happroach hnonempty z m).1
      obtain ⟨gB, hgB, hendsB, hagreeB⟩ := (happroach hnonempty z m).2
      have hgAroot : gA ∈ rays ω (gA 0) := by simpa only [hgA.1] using hgA
      have hendsAroot : EndsCCW (Ga ω (gA 0)) gA (Gb ω (gA 0)) := by
        simpa only [hgA.1] using hendsA
      have horderA0 := (hcofinal x₀ gs hgs gA hgAroot hendsAroot).1 hlimA
      have horderA : ∀ᶠ n in atTop, EndsCCW (Ga ω z) (gs n) gA := by
        filter_upwards [horderA0] with n hn
        exact (AhlbergHoffman.A2.PartA.endsCCW_congr_coalesce_aux
          (hGaCoal z x₀)).2 hn
      have hprefixA : AgreeUpTo (Ga ω z) gA m := fun i hi => (hagreeA i hi).symm
      have hcalEdge : ∀ᶠ n in atTop,
          Bs n z (Ga ω z 1) = (passageTime ω z (Ga ω z 1) : ℝ) := by
        filter_upwards [horderA] with n hn
        exact CornerAux.busemann_calibrates_prefix_of_endOrder
          hω (hGbRays z) (hGaRays z) hgA (hgs n).1 hmpos
          hendsA.rotate.rotate hprefixA hcut hn (hBs n)
      exact hcalEdge
    have hpathA := CornerAux.eventually_eq_on_ray
      hGaRays hfamilyA.1 hfamilyA.2.1 hBs hcalA
    intro x y
    obtain ⟨i, j, htail⟩ := hGaCoal x y
    have hxy : Ga ω x i = Ga ω y j := by simpa using htail 0
    have heq : ∀ᶠ n in atTop, Bs n x y = Ba x y := by
      filter_upwards [hpathA x i, hpathA y j] with n hx hy
      have hy' : Bs n y (Ga ω x i) = Ba y (Ga ω x i) := by
        calc
          Bs n y (Ga ω x i) = Bs n y (Ga ω y j) := by rw [hxy]
          _ = Ba y (Ga ω y j) := hy
          _ = Ba y (Ga ω x i) := by rw [hxy]
      have hN := R418.isBusemann_add (hBs n) x y (Ga ω x i)
      have hA := R418.isBusemann_add (hfamilyA.1 x) x y (Ga ω x i)
      rw [hx, hy'] at hN
      linarith
    exact (tendsto_congr' heq).2 tendsto_const_nhds
  · intro hlimB
    have hBb0 : IsBusemann ω (Gb ω 0) Bb :=
      R418.IsBusemann.of_coalesce hBb (hGbCoal x₀ 0)
    have hfamilyB := AhlbergHoffman.A2.PartA.coalescing_family_busemann
      hω hGbRays hGbCoal hBb0
    have hcalB : ∀ z, ∀ᶠ n in atTop,
        Bs n z (Gb ω z 1) = (passageTime ω z (Gb ω z 1) : ℝ) := by
      intro z
      obtain ⟨g₀, hg₀, hends₀, -⟩ := (happroach hnonempty z 0).1
      have hcut : ∃ m : ℕ, ¬ AgreeUpTo (Ga ω z) (Gb ω z) m := by
        by_contra hnone
        push Not at hnone
        apply hends₀.left_ne_right
        funext i
        exact hnone i i le_rfl
      obtain ⟨m, hcut⟩ := hcut
      have hmpos : 1 ≤ m := by
        by_contra hm
        have hm0 : m = 0 := by omega
        subst m
        apply hcut
        intro i hi
        have hi0 : i = 0 := by omega
        subst i
        exact (hGaRays z).1.trans (hGbRays z).1.symm
      obtain ⟨gB, hgB, hendsB, hagreeB⟩ := (happroach hnonempty z m).2
      have hcutB : ¬ AgreeUpTo gB (Ga ω z) m := by
        intro h
        apply hcut
        intro i hi
        exact (h i hi).symm.trans (hagreeB i hi)
      have hgBroot : gB ∈ rays ω (gB 0) := by simpa only [hgB.1] using hgB
      have hendsBroot : EndsCCW (Ga ω (gB 0)) gB (Gb ω (gB 0)) := by
        simpa only [hgB.1] using hendsB
      have horderB0 := (hcofinal x₀ gs hgs gB hgBroot hendsBroot).2 hlimB
      have horderB : ∀ᶠ n in atTop, EndsCCW gB (gs n) (Gb ω z) := by
        filter_upwards [horderB0] with n hn
        have hrot := (AhlbergHoffman.A2.PartA.endsCCW_congr_coalesce_aux
          (hGbCoal z x₀)).2 hn.rotate.rotate
        exact hrot.rotate
      have hcalEdge : ∀ᶠ n in atTop,
          Bs n z (Gb ω z 1) = (passageTime ω z (Gb ω z 1) : ℝ) := by
        have hfirstB : gB 1 = Gb ω z 1 := hagreeB 1 (by omega)
        filter_upwards [horderB] with n hn
        have hcal := CornerAux.busemann_calibrates_prefix_of_endOrder
          hω (hGaRays z) hgB (hGbRays z) (hgs n).1 hmpos
          hendsB hagreeB hcutB hn (hBs n)
        simpa only [hfirstB] using hcal
      exact hcalEdge
    have hpathB := CornerAux.eventually_eq_on_ray
      hGbRays hfamilyB.1 hfamilyB.2.1 hBs hcalB
    intro x y
    obtain ⟨i, j, htail⟩ := hGbCoal x y
    have hxy : Gb ω x i = Gb ω y j := by simpa using htail 0
    have heq : ∀ᶠ n in atTop, Bs n x y = Bb x y := by
      filter_upwards [hpathB x i, hpathB y j] with n hx hy
      have hy' : Bs n y (Gb ω x i) = Bb y (Gb ω x i) := by
        calc
          Bs n y (Gb ω x i) = Bs n y (Gb ω y j) := by rw [hxy]
          _ = Bb y (Gb ω y j) := hy
          _ = Bb y (Gb ω x i) := by rw [hxy]
      have hN := R418.isBusemann_add (hBs n) x y (Gb ω x i)
      have hB := R418.isBusemann_add (hfamilyB.1 x) x y (Gb ω x i)
      rw [hx, hy'] at hN
      linarith
    exact (tendsto_congr' heq).2 tendsto_const_nhds

/-- **The flux argument**: under A2, the common direction set of the
interior rays of `𝒪_J` is, almost surely, a single direction `u` in the kernel of `b − a`. The proof uses
the variation parametrization, interpolating cocycles, derivative profiles, the
invariant measure on levels, level-curve occurrences and the flux identity. -/
theorem exists_gap_dir_singleton (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Ga Gb : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b) :
    ∃ u : Plane, ‖u‖ = 1 ∧ b u - a u = 0 ∧
      ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, EndsCCW (Ga ω x) g (Gb ω x) → dir g = {u} := by
  exact CornerFlux.exists_gap_dir_singleton_of_premises P hP hab hGa hGb
    (exists_gap_common_dir P hP hab hGa hGb) (ae_gap_approach P hP hab hGa hGb)
    (ae_gap_cofinal P hP hab hGa hGb) (ae_gap_busemann_tendsto P hP hab hGa hGb)
    AhlbergHoffman.A2.PartA.mem_rays_of_isTightSuccessor
    AhlbergHoffman.A2.PartA.coalescing_family_busemann
    (fun _ hω _ _ hg hccw _ hB x y =>
      AhlbergHoffman.A2.PartA.sum_abs_busemann_sub_le hω hg hccw hB x y)
    CornerFlux.orbitSeparation

/-- **The corner direction** (conclusion): under A2, almost surely every
interior ray of `𝒪_J` has the genuine corner direction `p_J/|p_J|`, where `p_J ∈ ∂B` is the corner with
`J ⊆ I_{p_J}`. -/
theorem ae_gap_dir_eq_corner (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b)
    {Ga Gb : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b) :
    ∀ᵐ ω ∂P, ∀ p : Plane, μ.1 p = 1 →
      (∀ r : Plane →L[ℝ] ℝ, IsSupporting μ r → SlopeCCW a r b → r p = 1) →
        ∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, EndsCCW (Ga ω x) g (Gb ω x) → dir g = {‖p‖⁻¹ • p} := by
  obtain ⟨u, huNorm, huKer, hsingleton⟩ := exists_gap_dir_singleton P hP hab hGa hGb
  have hsubset := ae_gap_dir_subset P hP μ hμ hab hGa hGb
  have ha : IsSupporting μ a :=
    AhlbergHoffman.A2.PartA.isSupporting_of_isCanonicalFamily P hP μ hμ hGa
  have hb : IsSupporting μ b :=
    AhlbergHoffman.A2.PartA.isSupporting_of_isCanonicalFamily P hP μ hμ hGb
  filter_upwards [hsingleton, hsubset] with ω hsingleton hsubset
  intro p hpμ hpInterior x g hg hEnds
  have hEndpoints := endpoints_eq_one_of_arc_eval μ ha hb hab.2.2.1 p hpInterior
  have hpKer : (b - a) p = 0 := by
    simp only [sub_apply]
    rw [hEndpoints.2, hEndpoints.1]
    ring
  have huKer' : (b - a) u = 0 := by
    simpa only [sub_apply] using huKer
  have hdirSingleton := hsingleton x g hg hEnds
  have hdirSubset := hsubset x g hg hEnds
  have hcontact : u ∈ contactArc μ a ∪ contactArc μ b := by
    rw [hdirSingleton] at hdirSubset
    exact hdirSubset (by simp)
  have hdirection :=
    unit_kernel_direction_eq_normalized_point μ hab.2.2.1 hpμ hEndpoints.1 hEndpoints.2
      hpKer huKer' huNorm hcontact
  rw [hdirSingleton, hdirection]

/-- **Profiles**: under A2, almost surely every
interior ray of `𝒪_J` has a Busemann function whose rescalings `z ↦ B_g(0, z)/n` are locally uniformly
precompact, with every subsequential local uniform limit of the form `a(z) + f((b − a)(z))`, `f(0) = 0`, `f`
nondecreasing and `1`-Lipschitz (read on the lattice, as in `gap_direction_profile`). -/
theorem ae_gap_profile (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Ga Gb : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b) :
    ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, EndsCCW (Ga ω x) g (Gb ω x) →
      ∃ B : ℤ × ℤ → ℤ × ℤ → ℝ, IsBusemann ω g B ∧
        (∀ n : ℕ → ℕ, StrictMono n → ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ q : Plane → ℝ,
          Continuous q ∧ ∀ R ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ z : ℤ × ℤ,
            ‖toPlane z‖ ≤ R * n (φ k) →
              |B 0 z / n (φ k) - q ((n (φ k) : ℝ)⁻¹ • toPlane z)| ≤ ε) ∧
        ∀ n : ℕ → ℕ, StrictMono n → ∀ q : Plane → ℝ, Continuous q →
          (∀ R ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ z : ℤ × ℤ, ‖toPlane z‖ ≤ R * n k →
            |B 0 z / n k - q ((n k : ℝ)⁻¹ • toPlane z)| ≤ ε) →
          ∃ f : ℝ → ℝ, f 0 = 0 ∧ Monotone f ∧ LipschitzWith 1 f ∧
            ∀ w : Plane, q w = a w + f (b w - a w) := by
    have hsegments : ∀ᵐ ω ∂P, ∀ r : ℕ,
        ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop, ∀ x₀ : ℤ × ℤ, ∀ g ∈ rays ω x₀,
          EndsCCW (Ga ω x₀) g (Gb ω x₀) → ∀ B : ℤ × ℤ → ℤ × ℤ → ℝ,
            IsBusemann ω g B → ∀ u v : ℤ × ℤ,
              (|(u.1 : ℝ)| ≤ (r : ℝ) * m ∧ |(u.2 : ℝ)| ≤ (r : ℝ) * m) →
              (|(v.1 : ℝ)| ≤ (r : ℝ) * m ∧ |(v.2 : ℝ)| ≤ (r : ℝ) * m) →
              min (a (toPlane (v - u))) (b (toPlane (v - u))) - ε * m ≤ B u v ∧
                B u v ≤ max (a (toPlane (v - u))) (b (toPlane (v - u))) + ε * m := by
      apply ae_all_iff.2
      intro r
      simpa using ae_gap_segment P hP hab hGa hGb (r : ℝ)
    filter_upwards [hsegments] with ω hsegments
    intro x g hg hEnds
    obtain ⟨B, hB⟩ := R418.exists_isBusemann ω hg.2
    have hB00 : B 0 0 = 0 := by
      have h := R418.isBusemann_add hB 0 0 0
      linarith
    have hBpair : B 0 (0, 0) = 0 := by
      exact hB00
    refine ⟨B, hB, ?_, ?_⟩
    · intro n hn
      let ns : ℕ → ℕ := fun k => n (k + 1)
      have hns : StrictMono ns := by
        intro i j hij
        exact hn (Nat.add_lt_add_right hij 1)
      have hgood : ∀ r : ℕ, ∀ᶠ j : ℕ in atTop,
          ∀ z u : ℤ × ℤ, z ∈ profileGrid r (ns j) → u ∈ profileGrid r (ns j) →
            min (a (toPlane (u - z))) (b (toPlane (u - z))) -
                ((r : ℝ) + 1)⁻¹ * ns j ≤ B z u ∧
              B z u ≤ max (a (toPlane (u - z))) (b (toPlane (u - z))) +
                ((r : ℝ) + 1)⁻¹ * ns j := by
        intro r
        have hR := hsegments r (((r : ℝ) + 1)⁻¹) (by positivity)
        have hseq := hns.tendsto_atTop.eventually hR
        filter_upwards [hseq] with j hj
        intro z u hz hu
        have hzb := profileGrid_coords hz
        have hub := profileGrid_coords hu
        exact hj x g hg hEnds B hB z u hzb hub
      let N : ℕ → ℕ := fun r => Classical.choose (eventually_atTop.1 (hgood r))
      have hN : ∀ r j, N r ≤ j → ∀ z u : ℤ × ℤ,
          z ∈ profileGrid r (ns j) → u ∈ profileGrid r (ns j) →
            min (a (toPlane (u - z))) (b (toPlane (u - z))) -
                ((r : ℝ) + 1)⁻¹ * ns j ≤ B z u ∧
              B z u ≤ max (a (toPlane (u - z))) (b (toPlane (u - z))) +
                ((r : ℝ) + 1)⁻¹ * ns j := by
        intro r j hj
        exact (Classical.choose_spec (eventually_atTop.1 (hgood r))) j hj
      let σ : ℕ → ℕ := profileSubseq N
      have hσ : StrictMono σ := profileSubseq_strictMono N
      have hσN : ∀ k, N k ≤ σ k := profileSubseq_ge N
      have hσpos : ∀ k, 0 < σ k := profileSubseq_pos N
      let m : ℕ → ℕ := fun k => ns (σ k)
      have hmpos : ∀ k, 0 < m k := by
        intro k
        dsimp [m, ns]
        have hk : 0 < σ k + 1 := Nat.succ_pos _
        have hn' := hn (show σ k < σ k + 1 by omega)
        omega
      let K : NNReal := ⟨max ‖a‖ ‖b‖,
        le_trans (norm_nonneg a) (le_max_left ‖a‖ ‖b‖)⟩
      have hKa : ‖a‖ ≤ (K : ℝ) := by exact le_max_left _ _
      have hKb : ‖b‖ ≤ (K : ℝ) := by exact le_max_right _ _
      have hBabs : ∀ k, ∀ z u : ℤ × ℤ, z ∈ profileGrid k (m k) →
          u ∈ profileGrid k (m k) →
            |B z u| ≤ (K : ℝ) * ‖toPlane (u - z)‖ + ((k : ℝ) + 1)⁻¹ * m k := by
        intro k z u hz hu
        have hseg := hN k (σ k) (hσN k) z u hz hu
        have habsa : |a (toPlane (u - z))| ≤ (K : ℝ) * ‖toPlane (u - z)‖ := by
          rw [← Real.norm_eq_abs]
          exact (a.le_opNorm _).trans (mul_le_mul_of_nonneg_right hKa (norm_nonneg _))
        have habsb : |b (toPlane (u - z))| ≤ (K : ℝ) * ‖toPlane (u - z)‖ := by
          rw [← Real.norm_eq_abs]
          exact (b.le_opNorm _).trans (mul_le_mul_of_nonneg_right hKb (norm_nonneg _))
        have hmin : -(K : ℝ) * ‖toPlane (u - z)‖ ≤
            min (a (toPlane (u - z))) (b (toPlane (u - z))) := by
          apply le_min
          · simpa [neg_mul] using (abs_le.mp habsa).1
          · simpa [neg_mul] using (abs_le.mp habsb).1
        have hmax : max (a (toPlane (u - z))) (b (toPlane (u - z))) ≤
            (K : ℝ) * ‖toPlane (u - z)‖ := max_le (abs_le.mp habsa).2 (abs_le.mp habsb).2
        have hε : 0 ≤ ((k : ℝ) + 1)⁻¹ * m k := by positivity
        apply abs_le.mpr
        constructor
        · linarith [hseg.1, hmin]
        · linarith [hseg.2, hmax]
      let data : ℕ → (ℤ × ℤ) → ℝ := fun k z => B 0 z / (m k : ℝ)
      let point : ℕ → (ℤ × ℤ) → Plane := fun k z => profileScaledPoint (m k) z
      have hmod : ∀ k, ∀ z u : ℤ × ℤ, z ∈ profileGrid k (m k) →
          u ∈ profileGrid k (m k) →
            |data k z - data k u| ≤ (K : ℝ) * dist (point k z) (point k u) +
              ((k : ℝ) + 1)⁻¹ := by
        intro k z u hz hu
        have hadd := R418.isBusemann_add hB 0 z u
        have hpos : 0 < (m k : ℝ) := Nat.cast_pos.mpr (hmpos k)
        have hdiff : data k z - data k u = -(B z u / (m k : ℝ)) := by
          dsimp [data]
          rw [← sub_div]
          have hnum : B 0 z - B 0 u = -B z u := by linarith [hadd]
          rw [hnum]
          ring
        have hnorm : ‖toPlane (u - z)‖ = ‖toPlane (z - u)‖ := by
          rw [show u - z = -(z - u) by abel, R418.toPlane_neg, norm_neg]
        have hdist := profileScaledPoint_dist (hmpos k) z u
        have hscale := hBabs k z u hz hu
        have hdiv : |B z u| / (m k : ℝ) ≤
            (K : ℝ) * (‖toPlane (z - u)‖ / (m k : ℝ)) + ((k : ℝ) + 1)⁻¹ := by
          rw [div_le_iff₀ hpos]
          have hmul : ((K : ℝ) * (‖toPlane (z - u)‖ / (m k : ℝ)) +
              ((k : ℝ) + 1)⁻¹) * (m k : ℝ) =
                (K : ℝ) * ‖toPlane (z - u)‖ + ((k : ℝ) + 1)⁻¹ * (m k : ℝ) := by
            field_simp
          rw [hmul]
          simpa [hnorm] using hscale
        rw [hdiff, abs_neg, abs_div, abs_of_pos hpos]
        change |B z u| / (m k : ℝ) ≤
          (K : ℝ) * dist (profileScaledPoint (m k) z) (profileScaledPoint (m k) u) +
            ((k : ℝ) + 1)⁻¹
        rw [hdist]
        exact hdiv
      let grid : ℕ → Finset (ℤ × ℤ) := fun k => profileGrid k (m k)
      let ext : ℕ → Plane → ℝ := fun k =>
        finiteMcShane (grid k) (profileGrid_nonempty k (m k)) (point k) (data k) K
      have hextLip : ∀ k, LipschitzWith K (ext k) := by
        intro k
        exact lipschitz_finiteMcShane (grid k) (profileGrid_nonempty k (m k))
          (point k) (data k) K
      have hclose : ∀ k z, z ∈ grid k →
          |(ext k (point k z) - ext k 0) - data k z| ≤ 2 * ((k : ℝ) + 1)⁻¹ := by
        intro k z hz
        have hclosez := finiteMcShane_close (grid k) (profileGrid_nonempty k (m k))
          (point k) (data k) K (by positivity)
          (hmod k) z hz
        have hz0 : (0, 0) ∈ grid k := by simp [grid, profileGrid]; positivity
        have hclose0 := finiteMcShane_close (grid k) (profileGrid_nonempty k (m k))
          (point k) (data k) K (by positivity)
          (hmod k) (0, 0) hz0
        have hdata0 : data k (0, 0) = 0 := by
          dsimp [data]
          rw [hBpair]
          simp
        rw [hdata0] at hclose0
        calc
          |(ext k (point k z) - ext k 0) - data k z|
              ≤ |ext k (point k z) - data k z| + |ext k 0| := by
                have habs := abs_sub_le (ext k (point k z) - data k z) 0 (ext k 0)
                have horder : ext k (point k z) - ext k 0 - data k z =
                    (ext k (point k z) - data k z) - ext k 0 := by ring
                rw [horder]
                simpa [abs_neg] using habs
          _ ≤ ((k : ℝ) + 1)⁻¹ + ((k : ℝ) + 1)⁻¹ := by
                have hcz : |ext k (point k z) - data k z| ≤ ((k : ℝ) + 1)⁻¹ := by
                  change |ext k (point k z) - data k z| ≤ _ at hclosez
                  exact hclosez
                have hc0 : |ext k 0| ≤ ((k : ℝ) + 1)⁻¹ := by
                  have hp0 : point k (0, 0) = 0 := by
                    dsimp [point, profileScaledPoint]
                    rw [profileToPlane_pair_zero]
                    simp
                  simpa [ext, hp0, hdata0] using hclose0
                exact add_le_add hcz hc0
          _ = 2 * ((k : ℝ) + 1)⁻¹ := by ring
      let G : ℕ → Plane → ℝ := fun k w => ext k w - ext k 0
      have hGlip : ∀ k, LipschitzWith K (G k) := by
        intro k
        refine LipschitzWith.of_le_add_mul K fun w v => ?_
        have h := (hextLip k).le_add_mul w v
        dsimp [G]
        linarith
      let F : ℕ → C(Plane, ℝ) := fun k => ⟨G k, (hGlip k).continuous⟩
      have hF : ∀ k, LipschitzWith K (F k) := by
        intro k
        exact hGlip k
      have hF0 : ∀ k, F k 0 = 0 := by
        intro k
        simp [F, G]
      obtain ⟨ψ, hψ, q, hq, hconv⟩ :=
        exists_locally_uniform_subseq_of_lipschitz F K hF hF0
      let φ : ℕ → ℕ := fun k => σ (ψ k) + 1
      have hφ : StrictMono φ := by
        intro k l hkl
        exact Nat.add_lt_add_right ((hσ.comp hψ) hkl) 1
      refine ⟨φ, hφ, q, hq, ?_⟩
      intro R ε hε
      let r : ℕ := ⌈max R 0⌉₊
      let t : ℕ := ⌈4 / ε⌉₊
      have hlargeR : ∀ᶠ k : ℕ in atTop, r ≤ ψ k :=
        hψ.tendsto_atTop.eventually (eventually_ge_atTop r)
      have hlargeT : ∀ᶠ k : ℕ in atTop, t ≤ ψ k :=
        hψ.tendsto_atTop.eventually (eventually_ge_atTop t)
      have hconv' := hconv (r : ℝ) (ε / 2) (by positivity)
      filter_upwards [hconv', hlargeR, hlargeT] with k hconvk hrk htk
      intro z hz
      let j := ψ k
      have hjR : R ≤ (r : ℝ) := by
        dsimp [r]
        exact le_trans (le_max_left _ _) (Nat.le_ceil _)
      have hMpos : 0 < m j := hmpos j
      have hcoord1 : |(z.1 : ℝ)| ≤ (j : ℝ) * m j := by
        have hrj : (r : ℝ) ≤ (j : ℝ) := by exact_mod_cast hrk
        have hz' : ‖toPlane z‖ ≤ R * (m j : ℝ) := by simpa [φ, j, m, ns] using hz
        exact (Shape.abs_fst_le_norm_toPlane z).trans
          (le_trans hz' (mul_le_mul_of_nonneg_right (le_trans hjR hrj) (Nat.cast_nonneg _)))
      have hcoord2 : |(z.2 : ℝ)| ≤ (j : ℝ) * m j := by
        have hrj : (r : ℝ) ≤ (j : ℝ) := by exact_mod_cast hrk
        have hz' : ‖toPlane z‖ ≤ R * (m j : ℝ) := by simpa [φ, j, m, ns] using hz
        exact (Shape.abs_snd_le_norm_toPlane z).trans
          (le_trans hz' (mul_le_mul_of_nonneg_right (le_trans hjR hrj) (Nat.cast_nonneg _)))
      have hzgrid : z ∈ grid j := by
        exact profileGrid_mem_of_coords hcoord1 hcoord2
      have hpoint : ‖point j z‖ ≤ (r : ℝ) := by
        rw [profileScaledPoint_norm (hmpos j)]
        apply (div_le_iff₀ (Nat.cast_pos.mpr hMpos)).2
        have hrj : (r : ℝ) ≤ (j : ℝ) := by exact_mod_cast hrk
        have hz' : ‖toPlane z‖ ≤ R * (m j : ℝ) := by simpa [φ, j, m, ns] using hz
        exact le_trans hz' (mul_le_mul_of_nonneg_right hjR (Nat.cast_nonneg _))
      have hconvpoint := hconvk (point j z) hpoint
      have hclosepoint := hclose j z hzgrid
      have hsmall : 2 * ((j : ℝ) + 1)⁻¹ ≤ ε / 2 := by
        have hceil : 4 / ε ≤ (t : ℝ) := Nat.le_ceil _
        have htj : (t : ℝ) ≤ (j : ℝ) := by exact_mod_cast htk
        have hden : 4 / ε ≤ (j : ℝ) + 1 := by
          exact le_trans hceil (le_trans htj (le_add_of_nonneg_right (by norm_num)))
        have hdenpos : 0 < (j : ℝ) + 1 := by positivity
        rw [show 2 * ((j : ℝ) + 1)⁻¹ = 2 / ((j : ℝ) + 1) by rw [div_eq_mul_inv]]
        rw [div_le_iff₀ hdenpos]
        calc
          2 = (4 / ε) * (ε / 2) := by field_simp [ne_of_gt hε]; ring
          _ ≤ ((j : ℝ) + 1) * (ε / 2) :=
            mul_le_mul_of_nonneg_right hden (by positivity)
          _ = (ε / 2) * ((j : ℝ) + 1) := by ring
      have hsum : |data j z - q (point j z)| ≤
          |data j z - G j (point j z)| + |G j (point j z) - q (point j z)| :=
        by exact abs_sub_le (data j z) (G j (point j z)) (q (point j z))
      have hclose' : |data j z - G j (point j z)| ≤ 2 * ((j : ℝ) + 1)⁻¹ := by
        change |data j z - (ext j (point j z) - ext j 0)| ≤ _
        rw [abs_sub_comm]
        exact hclosepoint
      have : |data j z - q (point j z)| ≤ ε := by
        have hconvG : |G j (point j z) - q (point j z)| ≤ ε / 2 := by
          simpa [F, G] using hconvpoint
        linarith [hsum, hclose', hconvG, hsmall]
      simpa [φ, j, ns, data, point, profileScaledPoint] using this
    · intro n hn q hq hconv
      have hq0 : q 0 = 0 := by
        by_contra hne
        have hpos : 0 < |q 0| := abs_pos.mpr hne
        let ε : ℝ := |q 0| / 2
        have hε : 0 < ε := by dsimp [ε]; positivity
        have hzero := hconv 1 ε hε
        obtain ⟨k, hk⟩ := hzero.exists
        have hz := hk (0, 0) (by
          simp [profileToPlane_pair_zero])
        have hconst : B 0 (0, 0) / (n k : ℝ) = 0 := by rw [hBpair]; simp
        rw [hconst] at hz
        have hp0 : (n k : ℝ)⁻¹ • toPlane (0, 0) = 0 := by
          rw [profileToPlane_pair_zero]
          simp
        have hbound : |q 0| ≤ ε := by simpa [hp0] using hz
        dsimp [ε] at hbound
        linarith
      have hinc : ∀ v w : Plane,
          min (a (v - w)) (b (v - w)) ≤ q v - q w ∧
            q v - q w ≤ max (a (v - w)) (b (v - w)) := by
        have hadd : ∀ p q r : ℤ × ℤ, B p r = B p q + B q r := by
          intro p q r
          exact R418.isBusemann_add hB p q r
        have hseg : ∀ r : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
            ∀ z u : ℤ × ℤ,
              (|(z.1 : ℝ)| ≤ (r : ℝ) * n k ∧ |(z.2 : ℝ)| ≤ (r : ℝ) * n k) →
              (|(u.1 : ℝ)| ≤ (r : ℝ) * n k ∧ |(u.2 : ℝ)| ≤ (r : ℝ) * n k) →
                min (a (toPlane (u - z))) (b (toPlane (u - z))) - ε * n k ≤ B z u ∧
                  B z u ≤ max (a (toPlane (u - z))) (b (toPlane (u - z))) + ε * n k := by
          intro r ε hε
          have hev := hn.tendsto_atTop.eventually (hsegments r ε hε)
          filter_upwards [hev] with k hk
          intro z u hz hu
          exact hk x g hg hEnds B hB z u hz hu
        exact profile_increment_of_lattice_bounds B n hn q hq hadd hconv hseg
      exact profile_of_increment_bounds hab.2.2.1 hq0 hinc

end AhlbergHoffman.A2.PartB
