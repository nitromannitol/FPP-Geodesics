/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.MarkedDrift
public import AhlbergHoffman.A2.PartF.Stmt.VarParam
public import AhlbergHoffman.A2.PartF.Stmt.VarParamGraph
public import AhlbergHoffman.A2.PartF.Route.MarkedDrift.BoundM0Measurable
public import AhlbergHoffman.A2.PartF.Route.MarkedDrift.BoundM0
public import AhlbergHoffman.A2.PartE.Route.PocketExitTight

/-!
# A vertex on infinitely many marked side rays

Tightness propagates the root bound of the chord estimate to the
intersection of the reference ray with the pockets. Divergence of the reference family makes the bounded intersections a
finite set. Finite pigeonhole on the two signs and this set gives the result.
The statements are conditional on their explicit hypotheses.
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal

namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux PartB.CornerFlux.Contour OneCorner

namespace MarkedDriftAux

/-- An upper bound for the difference of two cocycles propagates along a ray
calibrated by the second cocycle. -/
theorem sub_le_on_tight_ray {ω : Config} {B b : Cocycle}
    (hB : Additive B) (hb : Additive b)
    (hBd : ∀ x y, |B x y| ≤ (passageTime ω x y : ℝ))
    (hbd : ∀ x y, |b x y| ≤ (passageTime ω x y : ℝ))
    {g : Ray} (hg : TightFor ω b g) {x w : Vertex} {M₀ : ℝ}
    (hroot : |B x (g 0) - b x (g 0)| ≤ M₀) (hw : w ∈ range g) :
    B x w - b x w ≤ M₀ := by
  obtain ⟨k, rfl⟩ := hw
  have hcal := PartE.pocketTight_b_eq_passage hb hbd hg k
  have hle : B (g 0) (g k) ≤ b (g 0) (g k) := by
    rw [hcal]
    exact (le_abs_self _).trans (hBd _ _)
  have h₀ := (le_abs_self _).trans hroot
  rw [hB x (g 0) (g k), hb x (g 0) (g k)]
  linarith only [hle, h₀]

/-- Divergence along a ray leaves finitely many vertices below a fixed level.
No injectivity of the ray is required. -/
theorem finite_ray_sublevel {g : Ray} {f : Vertex → ℝ}
    (hf : divergesAlong g f) (M₀ : ℝ) :
    {z : Vertex | z ∈ range g ∧ f z ≤ M₀}.Finite := by
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp (hf.eventually_gt_atTop M₀)
  apply ((Finset.range k₀).finite_toSet.image g).subset
  rintro z ⟨⟨k, rfl⟩, hk⟩
  apply mem_image_of_mem
  change k ∈ Finset.range k₀
  exact Finset.mem_range.mpr (lt_of_not_ge (fun h => (not_lt.mpr hk) (hk₀ k h)))

/-- Finite pigeonhole for rays with proof-valued domains. -/
theorem frequently_mem_marked_ray_of_finite {D : MarkedVarData} {C : Canon} {J : Chart}
    {O : OneSided} {G : MarkedArrows} {ξ : MarkedState D} {S : Set ℕ}
    (hS : S.Infinite) (K : Bool → Set Vertex) (hK : ∀ σ, (K σ).Finite)
    (hw : ∀ N ∈ S, ∃ (σ : Bool) (h : markedSideDomain C J O D σ ξ),
      ∃ w ∈ K σ, w ∈ range (markedSideRay C J O D G σ ξ (-(N : ℤ)) h)) :
    ∃ (σ : Bool) (z : Vertex), ∃ᶠ N : ℕ in atTop,
      ∃ h : markedSideDomain C J O D σ ξ,
        z ∈ range (markedSideRay C J O D G σ ξ (-(N : ℤ)) h) := by
  classical
  by_contra hno
  have hfin : ∀ (σ : Bool) (z : Vertex),
      {N : ℕ | ∃ h : markedSideDomain C J O D σ ξ,
        z ∈ range (markedSideRay C J O D G σ ξ (-(N : ℤ)) h)}.Finite := by
    intro σ z
    by_contra hinf
    exact hno ⟨σ, z, Nat.frequently_atTop_iff_infinite.mpr hinf⟩
  have hsub : S ⊆ ⋃ σ : Bool, ⋃ z ∈ K σ,
      {N : ℕ | ∃ h : markedSideDomain C J O D σ ξ,
        z ∈ range (markedSideRay C J O D G σ ξ (-(N : ℤ)) h)} := by
    intro N hN
    obtain ⟨σ, h, w, hwK, hwR⟩ := hw N hN
    simp only [mem_iUnion]
    exact ⟨σ, w, hwK, h, hwR⟩
  exact hS ((Set.finite_iUnion fun σ => (hK σ).biUnion fun z _ => hfin σ z).subset hsub)

end MarkedDriftAux
open MarkedDriftAux

theorem Route.F847 (hF843 : Stmt.F843) (hF844 : Stmt.F844) (hF846 : Stmt.F846)
    (hF837 : Stmt.F837) (hF747 : Stmt.F747) (hF711 : Stmt.F711)
    (hF712 : Stmt.F712) (hF835 : Stmt.F835) : Stmt.F847 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc A₀ Ms hMs hA₀ H₀ hH₀ hA
    X hX R hR Q₀ hQ₀ Xb hXb D hD G hG M hM ι
  classical
  let ν := markedMeasure P μ J O Ms Xb D M
  let πι := markedSplitMeasure P μ C J O Ms Xb D G M ι
  have hπν : πι ≪ ν := cond_absolutelyContinuous
  have hπM : πι ≪ M := hπν.trans Measure.restrict_le_self.absolutelyContinuous
  have hsplit := (hF835 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA
    hX hR hQ₀ Xb hXb hD hG hM).1 ι |>.1
  have hmem : ∀ᵐ ξ : MarkedState D ∂πι, ξ ∈ markedSplit P μ C J O Ms Xb D G ι :=
    ae_cond_mem₀ (hsplit.mono_ac Measure.restrict_le_self.absolutelyContinuous)
  have hrec := hF843 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA
    hX hR hQ₀ Xb hXb hD hG hM ι
  have hbound := hF844 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA
    hX hR hQ₀ Xb hXb hD hG
  have hhit := hF846 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA
    hX hR hQ₀ Xb hXb hD hG hM ι
  have hdiv := hF837 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA
    hX hR hQ₀ Xb hXb hD hG hM ι
  filter_upwards [hmem, hrec, hπν.ae_le hhit, hπν.ae_le hdiv,
    hπM.ae_le (markedCurrent_ae_env hM hbound),
    hπM.ae_le (markedCurrent_ae_env hM (hF711 P hP hμ hQ hC hJ hO Ms Xb D hD)),
    hπM.ae_le (markedCurrent_ae_env hM (hF712 P hP hμ hQ hC hJ hO Ms Xb D hD)),
    hπM.ae_le (markedCurrent_ae_env hM (hF747 P hP hμ hQ hC hJ hO Ms Xb D hD G hG 0))]
    with ξ hξ hrecξ hhitξ hdivξ hboundξ hb he ht
  have hgood : ξ ∈ markedGood P μ C J O Ms Xb D G := by
    cases ι
    · exact hξ.1
    · exact hξ.1
  have hSigma := hgood.1.1
  have hρ := hSigma.2.1
  obtain ⟨hl, hu, _⟩ := hgood.2
  obtain ⟨Mχ, hfreq⟩ := hrecξ hu
  have href : Additive (refCocycle O ι ξ.ρ ξ.ω) ∧
      (∀ x y, |refCocycle O ι ξ.ρ ξ.ω x y| ≤ (passageTime ξ.ω x y : ℝ)) := by
    cases ι
    · simpa only [refCocycle, Bool.false_eq_true, ite_false, ← (he ξ.ρ hρ).2] using
        ⟨(hb ξ.ρ hρ _ ⟨ξ.time_window.1.le.trans ξ.time_window.2.le, le_rfl⟩).1,
          (hb ξ.ρ hρ _ ⟨ξ.time_window.1.le.trans ξ.time_window.2.le, le_rfl⟩).2.1⟩
    · simpa only [refCocycle, ite_true, ← (he ξ.ρ hρ).1] using
        ⟨(hb ξ.ρ hρ 0 ⟨le_rfl, ξ.time_window.1.le.trans ξ.time_window.2.le⟩).1,
          (hb ξ.ρ hρ 0 ⟨le_rfl, ξ.time_window.1.le.trans ξ.time_window.2.le⟩).2.1⟩
  have hdom (σ : Bool) : markedSideDomain C J O D σ ξ := by
    cases σ
    · exact hu
    · exact hl
  let f : Bool → Vertex → ℝ := fun σ z =>
    refCocycle O ι ξ.ρ ξ.ω (markedXMinus D ξ 0) z -
      D.b ξ.ω ξ.ρ (markedSideTime C J O D σ ξ (hdom σ)) (markedXMinus D ξ 0) z
  let K : Bool → Set Vertex := fun σ =>
    {z | z ∈ range (refRay O ι ξ.ρ ξ.ω (markedXMinus D ξ 0)) ∧ f σ z ≤ 4 * (Mχ : ℝ) + 1}
  have hfinite (σ : Bool) : (K σ).Finite := by
    apply finite_ray_sublevel
    cases σ
    · exact (hdivξ hξ hl hu (markedXMinus D ξ 0)).2
    · exact (hdivξ hξ hl hu (markedXMinus D ξ 0)).1
  apply frequently_mem_marked_ray_of_finite (Nat.frequently_atTop_iff_infinite.mp hfreq) K hfinite
  intro N hN
  obtain ⟨hNpos, h₀, hNbound, hsmall⟩ := hN
  obtain ⟨bminus, bplus⟩ := (hboundξ ξ rfl hSigma).2 ι hl hu (Mχ : ℝ) N
    (Nat.cast_nonneg _) h₀ hNbound hsmall
  obtain ⟨σ, hσ, w, hwref, hwside⟩ := hhitξ hξ N hNpos
  refine ⟨σ, hσ, w, ⟨hwref, ?_⟩, hwside⟩
  have hI := nearest_parameters_mem ξ hl hu
  cases σ
  · have hbu := hb ξ.ρ hρ _ hI.2
    have htight := (ht ξ.ρ hρ _ (tPlus_mem D C J O ξ.ω ξ.ρ ξ.t hu).1
      (markedXMinus D ξ (-(N : ℤ)))).2.1
    exact sub_le_on_tight_ray href.1 hbu.1 href.2 hbu.2.1 htight.2 bminus hwside
  · have hbl := hb ξ.ρ hρ _ hI.1
    have htight := (ht ξ.ρ hρ _ (tMinus_mem C J O ξ.ω ξ.ρ ξ.t hl).1
      (markedXPlus D ξ (-(N : ℤ)))).2.1
    exact sub_le_on_tight_ray href.1 hbl.1 href.2 hbl.2.1 htight.2 bplus hwside

end AhlbergHoffman.A2.PartF
