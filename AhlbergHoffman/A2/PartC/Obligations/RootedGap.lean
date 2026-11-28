/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core
public import AhlbergHoffman.A2.Surface.SlopeSet
public import AhlbergHoffman.A2.Surface.IsGap
public import AhlbergHoffman.A2.PartB.Obligations.GapSet
public import AhlbergHoffman.A2.PartB.Obligations.Corner
public import AhlbergHoffman.A2.PartC.RootedGapAux.Sequence
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.Dir

/-!
# Rooted gap approximations

For one component `J = (a, b)` of `𝒮 \ D` with corner `p` (`J ⊆ I_p`). The order `G_a(0) < h_{n+1}^- < h_n^- < h_n^+ <
h_{n+1}^+ < G_b(0)` is read in the chart cut at `G_a(0)`.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartC

/-- **Rooted gap approximations**: under A2 there are Borel choices of root-`0` rays
`h_n^-, h_n^+` which, almost surely when `𝒪_J` is nonempty, lie in `𝒪_J` with genuine direction `p/|p|`, are
strictly ordered as `G_a(0) < h_{n+1}^- < h_n^- < h_n^+ < h_{n+1}^+ < G_b(0)`, and converge in finite prefixes
to `G_a(0)` and `G_b(0)`. -/
theorem exists_rooted_gap_rays (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b)
    {Ga Gb : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b) {p : Plane} (hp : μ.1 p = 1)
    (hJ : ∀ r : Plane →L[ℝ] ℝ, IsSupporting μ r → SlopeCCW a r b → r p = 1) :
    ∃ hm hp' : ℕ → Config → ℕ → ℤ × ℤ, (∀ n k, Measurable fun ω => hm n ω k) ∧
      (∀ n k, Measurable fun ω => hp' n ω k) ∧
      ∀ᵐ ω ∂P, (∃ g ∈ rays ω 0, EndsCCW (Ga ω 0) g (Gb ω 0)) →
        (∀ n, hm n ω ∈ rays ω 0 ∧ hp' n ω ∈ rays ω 0 ∧ dir (hm n ω) = {‖p‖⁻¹ • p} ∧
          dir (hp' n ω) = {‖p‖⁻¹ • p} ∧ EndsCCW (Ga ω 0) (hm (n + 1) ω) (hm n ω) ∧
          EndsCCW (Ga ω 0) (hm n ω) (hp' n ω) ∧ EndsCCW (Ga ω 0) (hp' n ω) (hp' (n + 1) ω) ∧
          EndsCCW (Ga ω 0) (hp' (n + 1) ω) (Gb ω 0)) ∧
        Tendsto (fun n => hm n ω) atTop (𝓝 (Ga ω 0)) ∧
        Tendsto (fun n => hp' n ω) atTop (𝓝 (Gb ω 0)) := by
  classical
  let A : Config → ℕ → ℤ × ℤ := fun ω => Ga ω 0
  let B : Config → ℕ → ℤ × ℤ := fun ω => Gb ω 0
  let param : Config → RootedGapAux.RootedGapParameters := fun ω => (ω, (A ω, B ω))
  have hApath : Measurable (fun ω => Ga ω 0) :=
    (measurable_pi_apply (0 : ℤ × ℤ)).comp hGa.1.1
  have hBpath : Measurable (fun ω => Gb ω 0) :=
    (measurable_pi_apply (0 : ℤ × ℤ)).comp hGb.1.1
  have hAcoord (k : ℕ) : Measurable fun ω => A ω k :=
    (measurable_pi_apply k).comp hApath
  have hBcoord (k : ℕ) : Measurable fun ω => B ω k :=
    (measurable_pi_apply k).comp hBpath
  have hparam : Measurable param := by
    exact measurable_id.prodMk (hApath.prodMk hBpath)
  let leftChoice (m : ℕ) : RootedGapAux.RootedGapParameters → ℕ → Fin 4 :=
    Classical.choose (RootedGapAux.exists_measurable_rootedGapRayChoices m)
  let rightChoice (m : ℕ) : RootedGapAux.RootedGapParameters → ℕ → Fin 4 :=
    Classical.choose (RootedGapAux.exists_measurable_rootedGapRightRayChoices m)
  have hleftChoiceCoord (m k : ℕ) : Measurable fun x => leftChoice m x k :=
    (Classical.choose_spec (RootedGapAux.exists_measurable_rootedGapRayChoices m)).1 k
  have hrightChoiceCoord (m k : ℕ) : Measurable fun x => rightChoice m x k :=
    (Classical.choose_spec (RootedGapAux.exists_measurable_rootedGapRightRayChoices m)).1 k
  have hleftChoiceMeas (m : ℕ) : Measurable fun ω => leftChoice m (param ω) :=
    measurable_pi_iff.2 fun k => (hleftChoiceCoord m k).comp hparam
  have hrightChoiceMeas (m : ℕ) : Measurable fun ω => rightChoice m (param ω) :=
    measurable_pi_iff.2 fun k => (hrightChoiceCoord m k).comp hparam
  have hleftChoiceValid (m : ℕ) (x : RootedGapAux.RootedGapParameters)
      (hx : ∃ c, RootedGapAux.codedRayRelation (x.1, c) ∧ AgreeUpTo (RootedGapAux.codedPath c) x.2.1 m ∧
        AhlbergHoffman.Planar.TreeSBtw x.2.1 (RootedGapAux.codedPath c) x.2.2) :=
    (Classical.choose_spec (RootedGapAux.exists_measurable_rootedGapRayChoices m)).2 x hx
  have hrightChoiceValid (m : ℕ) (x : RootedGapAux.RootedGapParameters)
      (hx : ∃ c, RootedGapAux.codedRayRelation (x.1, c) ∧ AgreeUpTo (RootedGapAux.codedPath c) x.2.2 m ∧
        AhlbergHoffman.Planar.TreeSBtw x.2.1 (RootedGapAux.codedPath c) x.2.2) :=
    (Classical.choose_spec (RootedGapAux.exists_measurable_rootedGapRightRayChoices m)).2 x hx
  let U : ℕ → Config → ℕ → ℤ × ℤ := fun m ω => RootedGapAux.codedPath (leftChoice m (param ω))
  let V : ℕ → Config → ℕ → ℤ × ℤ := fun m ω => RootedGapAux.codedPath (rightChoice m (param ω))
  have hUcoord (m k : ℕ) : Measurable fun ω => U m ω k := by
    exact (RootedGapAux.continuous_codedPath k).measurable.comp
      (hleftChoiceMeas m)
  have hVcoord (m k : ℕ) : Measurable fun ω => V m ω k := by
    exact (RootedGapAux.continuous_codedPath k).measurable.comp
      (hrightChoiceMeas m)
  let Good : Config → Prop := fun ω =>
    IsMetricConfig ω ∧ Ga ω 0 ∈ rays ω 0 ∧ Gb ω 0 ∈ rays ω 0 ∧
      (∃ g ∈ rays ω 0, EndsCCW (Ga ω 0) g (Gb ω 0)) ∧
      (∀ m, (∃ g ∈ rays ω 0, EndsCCW (Ga ω 0) g (Gb ω 0) ∧
          AgreeUpTo g (Ga ω 0) m) ∧
        ∃ g ∈ rays ω 0, EndsCCW (Ga ω 0) g (Gb ω 0) ∧ AgreeUpTo g (Gb ω 0) m) ∧
      (∀ gs : ℕ → ℕ → ℤ × ℤ,
        (∀ n, gs n ∈ rays ω 0 ∧ EndsCCW (Ga ω 0) (gs n) (Gb ω 0)) →
        ∀ g', g' ∈ rays ω (g' 0) → EndsCCW (Ga ω (g' 0)) g' (Gb ω (g' 0)) →
          (Tendsto gs atTop (𝓝 (Ga ω 0)) →
              ∀ᶠ n in atTop, EndsCCW (Ga ω 0) (gs n) g') ∧
            (Tendsto gs atTop (𝓝 (Gb ω 0)) →
              ∀ᶠ n in atTop, EndsCCW g' (gs n) (Gb ω 0)))
  have hCandidateLeft (ω : Config) (hω : Good ω) (m : ℕ) :
      IsRay ω (U m ω) ∧ AgreeUpTo (U m ω) (A ω) m ∧
        AhlbergHoffman.Planar.TreeSBtw (A ω) (U m ω) (B ω) := by
    rcases hω with ⟨hmetric, hAray, hBray, _, happ, _⟩
    obtain ⟨g, hg, hrest⟩ := (happ m).1
    rcases hrest with ⟨hEnds, hprefix⟩
    have htree := (endsCCW_iff_treeSBtw hmetric hAray hg hBray
      (hEnds.distinct).1 (hEnds.distinct).2.1 (hEnds.distinct).2.2).1 hEnds
    obtain ⟨c, hcoded, hcode⟩ := RootedGapAux.exists_code_of_rooted_ray hmetric hg
    have hwit : ∃ c, RootedGapAux.codedRayRelation (ω, c) ∧ AgreeUpTo (RootedGapAux.codedPath c) (A ω) m ∧
        AhlbergHoffman.Planar.TreeSBtw (A ω) (RootedGapAux.codedPath c) (B ω) := by
      refine ⟨c, hcoded, ?_, ?_⟩
      · simpa [A, hcode] using hprefix
      · simpa [A, B, hcode] using htree
    have hs := hleftChoiceValid m (param ω) hwit
    exact hs
  have hCandidateRight (ω : Config) (hω : Good ω) (m : ℕ) :
      IsRay ω (V m ω) ∧ AgreeUpTo (V m ω) (B ω) m ∧
        AhlbergHoffman.Planar.TreeSBtw (A ω) (V m ω) (B ω) := by
    rcases hω with ⟨hmetric, hAray, hBray, _, happ, _⟩
    obtain ⟨g, hg, hrest⟩ := (happ m).2
    rcases hrest with ⟨hEnds, hprefix⟩
    have htree := (endsCCW_iff_treeSBtw hmetric hAray hg hBray
      (hEnds.distinct).1 (hEnds.distinct).2.1 (hEnds.distinct).2.2).1 hEnds
    obtain ⟨c, hcoded, hcode⟩ := RootedGapAux.exists_code_of_rooted_ray hmetric hg
    have hwit : ∃ c, RootedGapAux.codedRayRelation (ω, c) ∧ AgreeUpTo (RootedGapAux.codedPath c) (B ω) m ∧
        AhlbergHoffman.Planar.TreeSBtw (A ω) (RootedGapAux.codedPath c) (B ω) := by
      refine ⟨c, hcoded, ?_, ?_⟩
      · simpa [B, hcode] using hprefix
      · simpa [A, B, hcode] using htree
    exact hrightChoiceValid m (param ω) hwit
  have hUtree : ∀ ω, Good ω → ∀ m, AhlbergHoffman.Planar.TreeSBtw (A ω) (U m ω) (B ω) := by
    intro ω hω m
    exact (hCandidateLeft ω hω m).2.2
  have hVtree : ∀ ω, Good ω → ∀ m, AhlbergHoffman.Planar.TreeSBtw (A ω) (V m ω) (B ω) := by
    intro ω hω m
    exact (hCandidateRight ω hω m).2.2
  have hUray : ∀ ω, Good ω → ∀ m, U m ω ∈ rays ω 0 := by
    intro ω hω m
    have hr := (hCandidateLeft ω hω m).1
    exact ⟨by simp [U, RootedGapAux.codedPath], hr⟩
  have hVray : ∀ ω, Good ω → ∀ m, V m ω ∈ rays ω 0 := by
    intro ω hω m
    have hr := (hCandidateRight ω hω m).1
    exact ⟨by simp [V, RootedGapAux.codedPath], hr⟩
  have hUprefix : ∀ ω, Good ω → ∀ m, AgreeUpTo (U m ω) (A ω) m := by
    intro ω hω m
    exact (hCandidateLeft ω hω m).2.1
  have hVprefix : ∀ ω, Good ω → ∀ m, AgreeUpTo (V m ω) (B ω) m := by
    intro ω hω m
    exact (hCandidateRight ω hω m).2.1
  have hUcofinal : ∀ ω, Good ω → ∀ g, g ∈ rays ω 0 → AhlbergHoffman.Planar.TreeSBtw (A ω) g (B ω) →
      Tendsto (fun m => U m ω) atTop (𝓝 (A ω)) →
        ∀ᶠ m in atTop, AhlbergHoffman.Planar.TreeSBtw (A ω) (U m ω) g := by
    intro ω hω g hg htree hlim
    rcases hω with ⟨hmetric, hAray, hBray, hgap, happ, hcof⟩
    have hGood' : Good ω := ⟨hmetric, hAray, hBray, hgap, happ, hcof⟩
    have hseq : ∀ m, U m ω ∈ rays ω 0 ∧ EndsCCW (A ω) (U m ω) (B ω) := by
      intro m
      exact ⟨hUray ω hGood' m,
        RootedGapAux.endsCCW_of_treeSBtw hmetric hAray (hUray ω hGood' m)
          hBray (hUtree ω hGood' m)⟩
    have hEnds := RootedGapAux.endsCCW_of_treeSBtw hmetric hAray hg hBray htree
    have hgroot : g 0 = 0 := hg.1
    have hco := hcof (fun m => U m ω) hseq g (by simpa [hgroot] using hg)
      (by simpa [A, B, hgroot] using hEnds)
    have hev := hco.1 hlim
    filter_upwards [hev] with m hm
    exact (endsCCW_iff_treeSBtw hmetric hAray (hUray ω hGood' m) hg
      (hm.distinct).1 (hm.distinct).2.1 (hm.distinct).2.2).1 hm
  have hVcofinal : ∀ ω, Good ω → ∀ g, g ∈ rays ω 0 → AhlbergHoffman.Planar.TreeSBtw (A ω) g (B ω) →
      Tendsto (fun m => V m ω) atTop (𝓝 (B ω)) →
        ∀ᶠ m in atTop, AhlbergHoffman.Planar.TreeSBtw g (V m ω) (B ω) := by
    intro ω hω g hg htree hlim
    rcases hω with ⟨hmetric, hAray, hBray, hgap, happ, hcof⟩
    have hGood' : Good ω := ⟨hmetric, hAray, hBray, hgap, happ, hcof⟩
    have hseq : ∀ m, V m ω ∈ rays ω 0 ∧ EndsCCW (A ω) (V m ω) (B ω) := by
      intro m
      exact ⟨hVray ω hGood' m,
        RootedGapAux.endsCCW_of_treeSBtw hmetric hAray (hVray ω hGood' m)
          hBray (hVtree ω hGood' m)⟩
    have hEnds := RootedGapAux.endsCCW_of_treeSBtw hmetric hAray hg hBray htree
    have hgroot : g 0 = 0 := hg.1
    have hco := hcof (fun m => V m ω) hseq g (by simpa [hgroot] using hg)
      (by simpa [A, B, hgroot] using hEnds)
    have hev := hco.2 hlim
    filter_upwards [hev] with m hm
    exact (endsCCW_iff_treeSBtw hmetric hg (hVray ω hGood' m) hBray
      (hm.distinct).1 (hm.distinct).2.1 (hm.distinct).2.2).1 hm
  have hseq := RootedGapAux.selectedGapSequences_spec A B U V Good (fun ω g => g ∈ rays ω 0)
    hUtree hVtree hUray hVray hUprefix hVprefix hUcofinal hVcofinal
  let hm : ℕ → Config → ℕ → ℤ × ℤ := RootedGapAux.selectedGapLeft A U
  let hp' : ℕ → Config → ℕ → ℤ × ℤ := RootedGapAux.selectedGapRight A B U V
  have hhm := RootedGapAux.measurable_selectedGapLeft A U hAcoord hUcoord
  have hhp := RootedGapAux.measurable_selectedGapRight A B U V hAcoord hBcoord hUcoord hVcoord
  refine ⟨hm, hp', ?_, ?_, ?_⟩
  · intro n k
    exact hhm n k
  · intro n k
    exact hhp n k
  · filter_upwards [ae_isMetricConfig P hP, hGa.1.2.1, hGb.1.2.1,
      PartB.ae_gap_approach P hP hab hGa hGb,
      PartB.ae_gap_cofinal P hP hab hGa hGb,
      PartB.ae_gap_dir_eq_corner P hP μ hμ hab hGa hGb] with
      ω hmetric hGaR hGbR happ hcof hdirection
    intro hroot
    obtain ⟨g, hg, hEnds⟩ := hroot
    have hGood : Good ω := by
      refine ⟨hmetric, hGaR 0, hGbR 0, ⟨g, hg, hEnds⟩, ?_, hcof 0⟩
      intro m
      have hAny : ∃ x : ℤ × ℤ, ∃ g ∈ rays ω x, EndsCCW (Ga ω x) g (Gb ω x) :=
        ⟨0, g, hg, hEnds⟩
      exact happ hAny 0 m
    have hGa0 : A ω ∈ rays ω 0 := by simpa [A] using hGaR 0
    have hGb0 : B ω ∈ rays ω 0 := by simpa [B] using hGbR 0
    have horders := fun n => hseq ω hGood n
    have hLeftRay : ∀ n, hm n ω ∈ rays ω 0 := by
      intro n
      cases n with
      | zero => exact hUray ω hGood 0
      | succ n => exact hUray ω hGood (RootedGapAux.firstNat (fun x m => n + 1 ≤ m ∧
          AhlbergHoffman.Planar.TreeSBtw (A x) (U m x) (hm n x)) ω)
    have hLeftTree : ∀ n, AhlbergHoffman.Planar.TreeSBtw (A ω) (hm n ω) (B ω) := by
      intro n
      cases n with
      | zero => change AhlbergHoffman.Planar.TreeSBtw (A ω) (U 0 ω) (B ω); exact hUtree ω hGood 0
      | succ j =>
        change AhlbergHoffman.Planar.TreeSBtw (A ω)
          (U (RootedGapAux.firstNat (fun x m => j + 1 ≤ m ∧
            AhlbergHoffman.Planar.TreeSBtw (A x) (U m x) (hm j x)) ω) ω) (B ω)
        exact hUtree ω hGood _
    have hRightRay : ∀ n, hp' n ω ∈ rays ω 0 := by
      intro n
      cases n with
      | zero => exact hVray ω hGood (RootedGapAux.firstNat (fun x m =>
          AhlbergHoffman.Planar.TreeSBtw (hm 0 x) (V m x) (B x)) ω)
      | succ n => exact hVray ω hGood (RootedGapAux.firstNat (fun x m => n + 1 ≤ m ∧
          AhlbergHoffman.Planar.TreeSBtw (hp' n x) (V m x) (B x)) ω)
    have hRightTree : ∀ n, AhlbergHoffman.Planar.TreeSBtw (A ω) (hp' n ω) (B ω) := by
      intro n
      cases n with
      | zero =>
        change AhlbergHoffman.Planar.TreeSBtw (A ω)
          (V (RootedGapAux.firstNat (fun x m =>
            AhlbergHoffman.Planar.TreeSBtw (hm 0 x) (V m x) (B x)) ω) ω) (B ω)
        exact hVtree ω hGood _
      | succ j =>
        change AhlbergHoffman.Planar.TreeSBtw (A ω)
          (V (RootedGapAux.firstNat (fun x m => j + 1 ≤ m ∧
            AhlbergHoffman.Planar.TreeSBtw (hp' j x) (V m x) (B x)) ω) ω) (B ω)
        exact hVtree ω hGood _
    have hLimitLeft : Tendsto (fun n => hm n ω) atTop (𝓝 (A ω)) := by
      rw [tendsto_pi_nhds]
      intro k
      have hev : ∀ᶠ n : ℕ in atTop, hm n ω k = A ω k := by
        filter_upwards [eventually_atTop.2 ⟨k, fun n hn => (horders n).2.2.2.2.1 k hn⟩]
        intro n hn
        exact hn
      exact tendsto_const_nhds.congr' (hev.mono fun n hn => hn.symm)
    have hLimitRight : Tendsto (fun n => hp' n ω) atTop (𝓝 (B ω)) := by
      rw [tendsto_pi_nhds]
      intro k
      have hev : ∀ᶠ n : ℕ in atTop, hp' n ω k = B ω k := by
        filter_upwards [eventually_atTop.2 ⟨k, fun n hn => (horders n).2.2.2.2.2 k hn⟩]
        intro n hn
        exact hn
      exact tendsto_const_nhds.congr' (hev.mono fun n hn => hn.symm)
    refine ⟨?_, hLimitLeft, hLimitRight⟩
    intro n
    rcases horders n with ⟨h1, h2, h3, h4, _, _⟩
    have hleftDir := hdirection p hp hJ 0 (hm n ω) (hLeftRay n)
      (RootedGapAux.endsCCW_of_treeSBtw hmetric hGa0 (hLeftRay n) hGb0 (hLeftTree n))
    have hrightDir := hdirection p hp hJ 0 (hp' n ω) (hRightRay n)
      (RootedGapAux.endsCCW_of_treeSBtw hmetric hGa0 (hRightRay n) hGb0 (hRightTree n))
    refine ⟨hLeftRay n, hRightRay n, hleftDir, hrightDir,
      RootedGapAux.endsCCW_of_treeSBtw hmetric hGa0 (hLeftRay (n + 1)) (hLeftRay n) h1,
      RootedGapAux.endsCCW_of_treeSBtw hmetric hGa0 (hLeftRay n) (hRightRay n) h2,
      RootedGapAux.endsCCW_of_treeSBtw hmetric hGa0 (hRightRay n) (hRightRay (n + 1)) h3,
      RootedGapAux.endsCCW_of_treeSBtw hmetric hGa0 (hRightRay (n + 1)) hGb0 h4⟩

end AhlbergHoffman.A2.PartC
