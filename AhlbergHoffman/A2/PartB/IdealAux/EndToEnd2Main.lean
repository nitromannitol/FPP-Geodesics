/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.IdealAux.EndToEnd2
public import AhlbergHoffman.A2.PartB.IdealAux.BitFinal
public import AhlbergHoffman.A2.PartB.IdealAux.DirConfined

/-!
# The ideal cut end to end, second form

The bit (`exists_bit_of_confined_late_witnesses`), the confined late statement
(`Late.ae_late_witnesses_confined_of_planar`), the bracketing (`ae_bracket`) and the direction set
(`exists_dir_set_confined`) are proved here. The remaining premises are the conclusions of
the stationary cocycle lemma (all three statements), the common direction set of a canonical family, the comparison lemma, the contact sector lemma, the
maximum case of the one-sided root transfer, and the two lattice contact lemmas.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace AhlbergHoffman.A2.PartB.Ideal

theorem exists_ideal_cut_of_pieces2 (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P)
    {q qU rE : Plane →L[ℝ] ℝ} (hqU : ∀ x : Plane, qU x = q (planeRot (planeRot (planeRot x))))
    {FL FU FE : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hL : IsCanonicalFamily P FL q)
    (hU : IsCanonicalFamily P FU qU) (hEx : IsCanonicalFamily P FE rE) (hsect : SlopeCCW qU rE q)
    (𝒰 : Config → Set (ℕ → ℤ × ℤ))
    (hm : MeasurableSet {p : Config × (ℕ → ℤ × ℤ) | p.2 ∈ 𝒰 p.1})
    (hcov : ∀ᵐ ω ∂P, ∀ z (g : ℕ → ℤ × ℤ), g ∈ 𝒰 (latticeShift z ω) ↔ (fun k => g k + z) ∈ 𝒰 ω)
    (htail : ∀ᵐ ω ∂P, ∀ g g' : ℕ → ℤ × ℤ, g ∈ rays ω (g 0) → g' ∈ rays ω (g' 0) → Coalesce g g' →
      (g ∈ 𝒰 ω ↔ g' ∈ 𝒰 ω))
    (hsub : ∀ᵐ ω ∂P, ∀ g ∈ 𝒰 ω, g ∈ rays ω (g 0) ∧ EndsIcc (FL ω (g 0)) (FU ω (g 0)) g)
    (hup : ∀ᵐ ω ∂P, ∀ g ∈ 𝒰 ω, ∀ h : ℕ → ℤ × ℤ, h ∈ rays ω (h 0) →
      EndsIcc (FL ω (h 0)) (FU ω (h 0)) h → EndsCCW (FE ω (g 0)) g h → h ∈ 𝒰 ω)
    (hL𝒰 : ∀ᵐ ω ∂P, ∀ x, FL ω x ∉ 𝒰 ω) (hU𝒰 : ∀ᵐ ω ∂P, ∀ x, FU ω x ∈ 𝒰 ω)
    -- extra premises: the comparison lemma and the maximum case of the one-sided root transfer
    (hA21 : GapSetAux.CompareStmt P)
    (hB03 : ∀ᵐ ω ∂P, ∀ (v x : ℤ × ℤ) (m : ℕ) (h : ℕ → ℤ × ℤ), h ∈ rays ω v →
      ¬ AgreeUpTo h (FL ω v) m → ¬ AgreeUpTo h (FU ω v) m → ¬ AgreeUpTo h (FE ω v) m →
      EndsIcc (FL ω v) (FU ω v) h →
      (∀ h' ∈ rays ω v, AgreeUpTo h' h m → h' = h ∨ EndsCCW (FE ω v) h' h) →
      ∀ k : ℕ → ℤ × ℤ, IsGeodesicPrefixLimit ω x h k →
        Coalesce k h ∨ Coalesce k (FE ω v) ∨ EndsCCW (FE ω v) h k)
    -- open inputs of the confined late assembly
    (hA17 : LateA17 P) (hlower : LowerContactStmt) (hupper : UpperContactStmt)
    -- conclusions of the stationary cocycle lemma and the contact sector lemma
    (hA11 : StationaryCocycleSlope P) (hA13 : SupportingOfRecovering)
    (hA12 : SlopeOfEnvironmental P) (hA27 : ContactCoalescence P) :
    ∃ r ∈ slopeSet P, ∃ G : Config → ℤ × ℤ → ℕ → ℤ × ℤ, IsCanonicalFamily P G r ∧
      ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ,
        (∀ g ∈ 𝒰 ω, g 0 = x → G ω x = g ∨ EndsCCW (FE ω x) (G ω x) g) ∧
        ∀ h ∈ rays ω x, EndsIcc (FL ω x) (FU ω x) h →
          (∀ g ∈ 𝒰 ω, g 0 = x → h = g ∨ EndsCCW (FE ω x) h g) →
            h = G ω x ∨ EndsCCW (FE ω x) h (G ω x) := by
  have hrefs : ∀ᵐ ω ∂P, ∀ x, FL ω x ∈ rays ω x ∧ FU ω x ∈ rays ω x ∧ FE ω x ∈ rays ω x := by
    filter_upwards [hL.1.2.1, hU.1.2.1, hEx.1.2.1] with ω h1 h2 h3 x using ⟨h1 x, h2 x, h3 x⟩
  have hext : ∀ᵐ ω ∂P, ∀ x, EndsCCW (FU ω x) (FE ω x) (FL ω x) := by
    filter_upwards [hA21 hU hEx hL] with ω h x using (h x).2 hsect
  have hLc : ∀ᵐ ω ∂P, ∀ x y, Coalesce (FL ω x) (FL ω y) := hL.1.2.2.2
  have hUc : ∀ᵐ ω ∂P, ∀ x y, Coalesce (FU ω x) (FU ω y) := hU.1.2.2.2
  have hEc : ∀ᵐ ω ∂P, ∀ x y, Coalesce (FE ω x) (FE ω y) := hEx.1.2.2.2
  have hnonempty : ∀ᵐ ω ∂P, ∀ x, ∃ g ∈ 𝒰 ω, g ∈ rays ω x := by
    filter_upwards [hU𝒰, hrefs] with ω h1 h2 x using ⟨FU ω x, h1 x, (h2 x).2.1⟩
  obtain ⟨G, hGm, hGcov, hGsel⟩ := exists_measurable_covariant_sector_infima P hP hEx.1.1 hrefs
    hext hEx.1.2.2.1 hm hcov hsub hnonempty
  have hG4 : ∀ᵐ ω ∂P, ∀ x, G ω x ∈ rays ω x ∧ EndsIcc (FL ω x) (FU ω x) (G ω x) ∧
      (∀ m, ∃ g ∈ 𝒰 ω, g ∈ rays ω x ∧ AgreeUpTo g (G ω x) m) ∧
      ∀ g ∈ 𝒰 ω, g ∈ rays ω x → G ω x = g ∨ EndsCCW (FE ω x) (G ω x) g := by
    filter_upwards [hGsel] with ω h x
    exact ⟨(h x).1, (h x).2.1, (h x).2.2.1, fun g hg hgx => (h x).2.2.2.1 g hg hgx.1⟩
  have hcompat : ∀ᵐ ω ∂P, ∀ x i k, G ω (G ω x i) k = G ω x (i + k) :=
    ae_compat P hP 𝒰 hrefs hext hLc hUc hEc htail hsub hup hL𝒰 hG4 hB03
  have hfacts : RootedFacts P FL FU FE 𝒰 G := ⟨hGm, hGcov, hGsel, hcompat⟩
  have hRay : ∀ᵐ ω ∂P, ∀ x, G ω x ∈ rays ω x := by
    filter_upwards [hGsel] with ω h x using (h x).1
  have hGsect : ∀ᵐ ω ∂P, ∀ x, EndsIcc (FL ω x) (FU ω x) (G ω x) := by
    filter_upwards [hGsel] with ω h x using (h x).2.1
  have hinf : ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ,
      (∀ g ∈ 𝒰 ω, g 0 = x → G ω x = g ∨ EndsCCW (FE ω x) (G ω x) g) ∧
        ∀ h ∈ rays ω x, EndsIcc (FL ω x) (FU ω x) h →
          (∀ g ∈ 𝒰 ω, g 0 = x → h = g ∨ EndsCCW (FE ω x) h g) →
            h = G ω x ∨ EndsCCW (FE ω x) h (G ω x) := by
    filter_upwards [hGsel] with ω h x using ⟨(h x).2.2.2.1, (h x).2.2.2.2⟩
  have hlate : LateConfinedStmt P FL FU :=
    lateConfined_of_inputs P hP hqU hL hU hA17 hA21 hlower hupper
  have hCcov : ∀ᵐ ω ∂P, ∀ z (g : ℕ → ℤ × ℤ), g ∈ familyClass G (latticeShift z ω) ↔
      (fun k => g k + z) ∈ familyClass G ω := by
    filter_upwards [hGcov] with ω h z g
    exact familyRays_covariant (fun x z => h x z) z g
  have hCtail : ∀ᵐ ω ∂P, ∀ g ∈ familyClass G ω, ∀ i, (fun k => g (i + k)) ∈ familyClass G ω := by
    filter_upwards [hcompat] with ω h g hg i using familyRays_tail h hg i
  have hCsec : ∀ᵐ ω ∂P, ∀ g ∈ familyClass G ω,
      g ∈ rays ω (g 0) ∧ EndsIcc (FL ω (g 0)) (FU ω (g 0)) g := by
    filter_upwards [hRay, hGsect] with ω h1 h2 g hg using familyRays_sector h1 h2 hg
  -- the bit, from the confined late witnesses
  have hgen : ∀ Pr : Config → Set (ℕ → ℤ × ℤ),
      MeasurableSet {p : Config × (ℕ → ℤ × ℤ) | p.2 ∈ Pr p.1} →
      (∀ᵐ ω ∂P, ∀ z (g : ℕ → ℤ × ℤ), g ∈ Pr (latticeShift z ω) ↔ (fun k => g k + z) ∈ Pr ω) →
      (∀ᵐ ω ∂P, ∀ g g' : ℕ → ℤ × ℤ, g ∈ rays ω (g 0) → g' ∈ rays ω (g' 0) →
        Coalesce g g' → (g ∈ Pr ω ↔ g' ∈ Pr ω)) →
      0 < P {ω | ∃ g ∈ {g | ∃ x, g = G ω x}, g 0 = 0 ∧ g ∈ Pr ω} →
      ∀ᵐ ω ∂P, ∀ (x : ℤ × ℤ) (R M : ℕ),
        (∃ k ≥ M, ∃ g ∈ {g | ∃ x, g = G ω x}, g ∈ Pr ω ∧ g 0 = FL ω x k ∧
          EndsIcc (FL ω x) (FU ω x) g ∧
          (∀ i, Late.InSector (FL ω x) (FU ω x) (g i)) ∧
          ∀ i, (R : ℤ) < max |(g i).1| |(g i).2|) ∧
        ∃ k ≥ M, ∃ g ∈ {g | ∃ x, g = G ω x}, g ∈ Pr ω ∧ g 0 = FU ω x k ∧
          EndsIcc (FL ω x) (FU ω x) g ∧
          (∀ i, Late.InSector (FL ω x) (FU ω x) (g i)) ∧
          ∀ i, (R : ℤ) < max |(g i).1| |(g i).2| := by
    intro Pr h1 h2 h3 h4
    filter_upwards [hlate (familyClass G) Pr (measurableSet_familyRays hGm) h1 hCcov h2 hCtail
      hCsec h3 h4] with ω h x R M
    obtain ⟨⟨k, hk, g, hg, hp, h0, hs, hR, hI⟩, ⟨k', hk', g', hg', hp', h0', hs', hR', hI'⟩⟩ :=
      h x R M
    exact ⟨⟨k, hk, g, hg, hp, h0, hs, hI, hR⟩, ⟨k', hk', g', hg', hp', h0', hs', hI', hR'⟩⟩
  have henv : ∀ᵐ ω ∂P, CompatEnv ω (𝒰 ω) (FL ω) (FU ω) (FE ω) (G ω) := by
    filter_upwards [ae_isMetricConfig P hP, hrefs, hext, hLc, hUc, hEc, htail, hsub, hup, hL𝒰,
      hG4] with ω hω h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    exact ⟨hω, h1, h2, h3, h4, h5, h6, h8, h7, h9, fun y =>
      ⟨(h10 y).1, (h10 y).2.1, (h10 y).2.2.1, (h10 y).2.2.2⟩⟩
  have hbit : ∃ β : Bool, ∀ᵐ ω ∂P, ∀ x, (G ω x ∈ 𝒰 ω ↔ β = true) :=
    exists_bit_of_confined_late_witnesses P 𝒰 henv hcompat
      (fun hpos => hgen 𝒰 hm hcov htail hpos)
      (fun hpos => hgen (fun ω => (𝒰 ω)ᶜ) hm.compl
        (by filter_upwards [hcov] with ω h z g using not_congr (h z g))
        (by filter_upwards [htail] with ω h g g' hg hg' hc using not_congr (h g g' hg hg' hc))
        hpos)
  obtain ⟨β, hβ⟩ := hbit
  -- late witnesses for the class of `G` and the bit property
  let Pr : Config → Set (ℕ → ℤ × ℤ) := fun ω => {g | g ∈ 𝒰 ω ↔ β = true}
  have hPrm : MeasurableSet {p : Config × (ℕ → ℤ × ℤ) | p.2 ∈ Pr p.1} := by
    cases β
    · have : {p : Config × (ℕ → ℤ × ℤ) | p.2 ∈ Pr p.1} = {p | p.2 ∈ 𝒰 p.1}ᶜ := by
        ext p; simp [Pr]
      rw [this]; exact hm.compl
    · have : {p : Config × (ℕ → ℤ × ℤ) | p.2 ∈ Pr p.1} = {p | p.2 ∈ 𝒰 p.1} := by
        ext p; simp [Pr]
      rw [this]; exact hm
  have hPrcov : ∀ᵐ ω ∂P, ∀ z (g : ℕ → ℤ × ℤ), g ∈ Pr (latticeShift z ω) ↔
      (fun k => g k + z) ∈ Pr ω := by
    filter_upwards [hcov] with ω h z g
    show (g ∈ 𝒰 (latticeShift z ω) ↔ β = true) ↔ ((fun k => g k + z) ∈ 𝒰 ω ↔ β = true)
    rw [h z g]
  have hPrtail : ∀ᵐ ω ∂P, ∀ g g' : ℕ → ℤ × ℤ, g ∈ rays ω (g 0) → g' ∈ rays ω (g' 0) →
      Coalesce g g' → (g ∈ Pr ω ↔ g' ∈ Pr ω) := by
    filter_upwards [htail] with ω h g g' hg hg' hc
    show (g ∈ 𝒰 ω ↔ β = true) ↔ (g' ∈ 𝒰 ω ↔ β = true)
    rw [h g g' hg hg' hc]
  have hpos : 0 < P {ω | ∃ g ∈ familyClass G ω, g 0 = 0 ∧ g ∈ Pr ω} := by
    refine pos_measure_of_ae P ?_
    filter_upwards [hβ, hRay] with ω h1 h2
    exact ⟨G ω 0, ⟨0, rfl⟩, (h2 0).1, h1 0⟩
  have hconf := hlate (familyClass G) Pr (measurableSet_familyRays hGm) hPrm hCcov hPrcov hCtail
    hCsec hPrtail hpos
  have hwit : ∀ᵐ ω ∂P, ∀ (x : ℤ × ℤ) (R M : ℕ),
      (∃ k ≥ M, ∃ g ∈ {g | ∃ x, g = G ω x}, g ∈ Pr ω ∧ g 0 = FL ω x k ∧
        EndsIcc (FL ω x) (FU ω x) g ∧ (∀ i, Late.InSector (FL ω x) (FU ω x) (g i)) ∧
        ∀ i, (R : ℤ) < max |(g i).1| |(g i).2|) ∧
      ∃ k ≥ M, ∃ g ∈ {g | ∃ x, g = G ω x}, g ∈ Pr ω ∧ g 0 = FU ω x k ∧
        EndsIcc (FL ω x) (FU ω x) g ∧ (∀ i, Late.InSector (FL ω x) (FU ω x) (g i)) ∧
        ∀ i, (R : ℤ) < max |(g i).1| |(g i).2| := by
    filter_upwards [hconf] with ω h x R M
    obtain ⟨⟨k, hk, g, hg, hp, h0, hs, hR, hc⟩, ⟨k', hk', g', hg', hp', h0', hs', hR', hc'⟩⟩ :=
      h x R M
    exact ⟨⟨k, hk, g, hg, hp, h0, hs, hc, hR⟩, ⟨k', hk', g', hg', hp', h0', hs', hc', hR'⟩⟩
  -- bracketing
  have hbrk := ae_bracket P hP 𝒰 Pr β hrefs hext hLc hUc hEc htail hsub hup hL𝒰 hU𝒰 hG4 hβ
    hcompat hwit
  -- direction set
  obtain ⟨K, hKne, hKc, hKcon, hK⟩ := exists_dir_set_confined P hP hqU hL hU hGm hRay hGsect
    hGcov hcompat henv hlate hA17 hA21
  -- favorable half
  have hnc : ∀ᵐ ω ∂P, ∀ x, ¬ Coalesce (FE ω x) (G ω x) := by
    filter_upwards [ae_isMetricConfig P hP, hrefs, hext, hGsel] with ω hm h2 h3 h4 x hc
    have heq := (coalesce_iff_eq_of_mem_rays hm (h2 x).2.2 (h4 x).1).1 hc
    exact not_endsIcc_exterior hm (h2 x).1 (h2 x).2.1 (h2 x).2.2 (h3 x) (heq ▸ (h4 x).2.1)
  have hhalf : ∀ n, (1 / 2 : ℝ) ≤
      (∑ z ∈ weakSquare n, P.real {ω | FavorableRel β FE G ω z 0}) /
        ((weakSquare n).card : ℝ) := fun n =>
    favorableRel_half P hP β hEx.1 hGm hRay
      (by filter_upwards [hGcov] with ω hω z x using hω x z) hnc n
  have hFavM := hFavM_of_canonical (P := P) β hEx hGm
  have hGcov' : ∀ᵐ ω ∂P, ∀ z x,
      G (latticeShift z ω) x = fun k => G ω (x + z) k - z := by
    filter_upwards [hGcov] with ω h z x using h x z
  obtain ⟨μ, hμ, -, -⟩ := exists_isShapeNorm_of_assumptionA2 P hP
  obtain ⟨ν, hν, hνhalf⟩ := exists_stationary_limit_retaining hP G hGm hRay hGcov'
    (FavorableRel β FE G) hFavM hbrk hhalf
  obtain ⟨r, hr, hdir⟩ := exists_supporting_contactArc_of_weakLimit P hP hA11 hA13 hμ hK hν hνhalf
  have hcoal := ae_coalesce_of_dir_subset_contactArc_family P hP hA27 hGm hRay hGcov hcompat
    hμ hr hdir
  obtain ⟨s, hs⟩ := exists_isCanonicalFamily_of_coalescing P hP hA12 hGm hRay hGcov hcoal
  exact ⟨s, ⟨G, hs⟩, G, hs, hinf⟩

end AhlbergHoffman.A2.PartB.Ideal
