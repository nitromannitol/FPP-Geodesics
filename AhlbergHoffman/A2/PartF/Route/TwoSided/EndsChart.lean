/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.TwoSided
public import AhlbergHoffman.A2.PartF.Route.TwoSided.Ends

/-!
# The reflected chart and the reflected rational bin

Proof of `isChart_reflected`. With `Hs ρ = ρ ∘ planeH` and the chart
`J' = (Hs ρ_r, Hs ρ_ℓ)`: the arc, interior and open bins of `J'` are the preimages under `Hs` of those
of `J` (`mem_arc_Hs_iff`, `mem_int_Hs_iff`, `mem_openBin_Hs_iff`, the clauses of the reflection of slopes proved here for
all `Hs`, `J`, `J'` without a slope net), the realized bigeodesic slopes correspond
(`mem_bigeoSlopes_Hs_iff`), and `planeH` is a linear isometry, so (C1) transfers to `J'`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux

namespace TwoSidedAux

section Slopes

variable {μ : PlaneNorm} {Hs : Slope → Slope} {J J' : Chart}

theorem mem_arc_Hs_iff (hsym : ∀ x, μ.1 (planeRot x) = μ.1 x ∧ μ.1 (planeRefl x) = μ.1 x)
    (hHs : ∀ ρ u, Hs ρ u = ρ (planeH u)) (hJ'l : J'.ρl = Hs J.ρr) (hJ'r : J'.ρr = Hs J.ρl)
    (ρ : Slope) : ρ ∈ J'.arc μ ↔ Hs ρ ∈ J.arc μ := by
  have hHH := Hs_Hs hHs
  simp only [Chart.arc, mem_ofPred_eq]
  rw [isSupporting_Hs_iff hHs hsym, hJ'l, hJ'r]
  have e1 : Hs ρ = J.ρl ↔ ρ = Hs J.ρl := by
    constructor
    · intro h
      rw [← h, hHH]
    · intro h
      rw [h, hHH]
  have e2 : Hs ρ = J.ρr ↔ ρ = Hs J.ρr := by
    constructor
    · intro h
      rw [← h, hHH]
    · intro h
      rw [h, hHH]
  have e3 : SlopeCCW J.ρr (Hs ρ) J.ρl ↔ SlopeCCW (Hs J.ρl) ρ (Hs J.ρr) := by
    have h := slopeCCW_Hs_iff hHs (Hs J.ρr) ρ (Hs J.ρl)
    rw [hHH, hHH] at h
    exact h
  rw [e1, e2, e3]
  tauto

theorem mem_int_Hs_iff (hsym : ∀ x, μ.1 (planeRot x) = μ.1 x ∧ μ.1 (planeRefl x) = μ.1 x)
    (hHs : ∀ ρ u, Hs ρ u = ρ (planeH u)) (hJ'l : J'.ρl = Hs J.ρr) (hJ'r : J'.ρr = Hs J.ρl)
    (ρ : Slope) : ρ ∈ J'.int μ ↔ Hs ρ ∈ J.int μ := by
  have hHH := Hs_Hs hHs
  simp only [Chart.int, mem_ofPred_eq]
  rw [isSupporting_Hs_iff hHs hsym, hJ'l, hJ'r]
  have e3 : SlopeCCW J.ρr (Hs ρ) J.ρl ↔ SlopeCCW (Hs J.ρl) ρ (Hs J.ρr) := by
    have h := slopeCCW_Hs_iff hHs (Hs J.ρr) ρ (Hs J.ρl)
    rw [hHH, hHH] at h
    exact h
  rw [e3]

theorem mem_openBin_Hs_iff (hsym : ∀ x, μ.1 (planeRot x) = μ.1 x ∧ μ.1 (planeRefl x) = μ.1 x)
    (hHs : ∀ ρ u, Hs ρ u = ρ (planeH u)) (hJ'l : J'.ρl = Hs J.ρr) (hJ'r : J'.ρr = Hs J.ρl)
    (α β ρ : Slope) : ρ ∈ J'.openBin μ (Hs β) (Hs α) ↔ Hs ρ ∈ J.openBin μ α β := by
  simp only [Chart.openBin, mem_ofPred_eq]
  rw [mem_arc_Hs_iff hsym hHs hJ'l hJ'r, r_Hs hHs, r_Hs hHs, r_Hs hHs]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, by linarith, by linarith⟩

/-- (C1) transfers to the reflected chart: `planeH` is a linear isometry preserving `μ`, the cone
`{d₂ > 2 s_J |d₁|}` is invariant under `d₁ ↦ -d₁`. -/
theorem C1_of_reflected (hsym : ∀ x, μ.1 (planeRot x) = μ.1 x ∧ μ.1 (planeRefl x) = μ.1 x)
    (hHs : ∀ ρ u, Hs ρ u = ρ (planeH u)) (harc : ∀ ρ, ρ ∈ J'.arc μ ↔ Hs ρ ∈ J.arc μ)
    (hC1 : J.C1 μ) : J'.C1 μ := by
  obtain ⟨c, hc, w, hw, hcont, hcone⟩ := hC1
  let iso : Plane →ₗᵢ[ℝ] Plane := ⟨planeHL.toLinearMap, fun u => norm_planeH u⟩
  have hang : ∀ u v : Plane, InnerProductGeometry.angle (planeH u) (planeH v) =
      InnerProductGeometry.angle u v := fun u v => iso.angle_map u v
  have hflip : ∀ d : Plane, InnerProductGeometry.angle d (planeH c) =
      InnerProductGeometry.angle (planeH d) c := fun d => by
    have h := hang d (planeH c)
    rw [planeH_planeH] at h
    exact h.symm
  refine ⟨planeH c, by rw [norm_planeH, hc], w, hw, fun ρ hρ d hd => ?_, fun d hd hlt => ?_⟩
  · rw [hflip]
    refine hcont (Hs ρ) ((harc ρ).1 hρ) (planeH d) ⟨by rw [norm_planeH]; exact hd.1, ?_⟩
    rw [seminorm_planeH hsym, hHs, planeH_planeH]
    exact hd.2
  · rw [hflip] at hlt
    have h := hcone (planeH d) (by rw [norm_planeH]; exact hd) hlt
    rwa [planeH_apply_zero, planeH_apply_one, abs_neg] at h

end Slopes

theorem busemannLinearTo_Hs_iff {Hs : Slope → Slope} (hHs : ∀ ρ u, Hs ρ u = ρ (planeH u))
    (ω : Config) (g : Ray) (ρ : Slope) :
    BusemannLinearTo (PartA.configMap gridHRefl ω) (fun n => gridHRefl (g n)) (Hs ρ) ↔
      BusemannLinearTo ω g ρ :=
  busemannLinearTo_configMap_gridHRefl_iff ω g ρ (Hs ρ) (fun u => by rw [hHs, planeH])

/-- `Hs` carries the realized bigeodesic slopes of `ω` at `x` to those of `Hc ω` at `Hx`. -/
theorem mem_bigeoSlopes_Hs_iff {Hs : Slope → Slope} (hHs : ∀ ρ u, Hs ρ u = ρ (planeH u))
    (ω : Config) (x : Vertex) (ρ : Slope) :
    ρ ∈ bigeoSlopes ω x ↔
      Hs ρ ∈ bigeoSlopes (PartA.configMap gridHRefl ω) (gridHRefl x) := by
  constructor
  · rintro ⟨q, hinj, hbi, h0, hl⟩
    refine ⟨fun n => gridHRefl (q n), gridHRefl.injective.comp hinj, ?_, by simp [h0], ?_⟩
    · exact (isBigeodesic_configMap_gridHRefl_iff ω q).2 hbi
    · exact (busemannLinearTo_Hs_iff hHs ω (fun n : ℕ => q n) ρ).2 hl
  · rintro ⟨q, hinj, hbi, h0, hl⟩
    refine ⟨fun n => gridHRefl (q n), gridHRefl.injective.comp hinj, ?_, ?_, ?_⟩
    · refine (isBigeodesic_configMap_gridHRefl_iff ω _).1 ?_
      simpa only [gridHRefl_gridHRefl] using hbi
    · simp [h0, gridHRefl_gridHRefl]
    · refine (busemannLinearTo_Hs_iff hHs ω (fun n : ℕ => gridHRefl (q n)) ρ).1 ?_
      simpa only [gridHRefl_gridHRefl] using hl

end TwoSidedAux

open TwoSidedAux in
/-- **The reflected chart and the reflected
rational bin.** -/
theorem Route.F460 : Stmt.F460 := by
  intro P _ hP μ hμ Q hQ J hJ Hs hHs J' hJ'l hJ'r α β hI
  have hHs' : ∀ ρ u, Hs ρ u = ρ (planeH u) := hHs
  have hsym := isShapeNorm_symmetric P hP.symmetric hμ
  have hHH := Hs_Hs hHs'
  have harc := mem_arc_Hs_iff hsym hHs' hJ'l hJ'r
  have hint := mem_int_Hs_iff hsym hHs' hJ'l hJ'r
  have hSupp := isSupporting_Hs_iff hHs' hsym
  obtain ⟨hl, hr, hne, hsl, hsr, hC1, hC2⟩ := hJ
  obtain ⟨hαQ, hαJ, hβQ, hβJ, hαβ⟩ := hI
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, C1_of_reflected hsym hHs' harc hC1, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hJ'l]
    exact Hs_mem_net hHs' hQ hr
  · rw [hJ'r]
    exact Hs_mem_net hHs' hQ hl
  · rw [hJ'l, hJ'r]
    intro h
    apply hne
    have h' := congrArg Hs h
    rw [hHH, hHH] at h'
    exact h'.symm
  · rw [hJ'l]
    exact (hSupp _).2 hsr
  · rw [hJ'r]
    exact (hSupp _).2 hsl
  · filter_upwards [(measurePreserving_configMap_gridHRefl hP).quasiMeasurePreserving.ae hC2]
      with ω hω
    obtain ⟨x, ρ, hρ, hρint⟩ := hω
    refine ⟨gridHRefl x, Hs ρ, ?_, ?_⟩
    · have h := (mem_bigeoSlopes_Hs_iff hHs' (PartA.configMap gridHRefl ω) x ρ).1 hρ
      rwa [configMap_gridHRefl_gridHRefl] at h
    · rw [hint, hHH]
      exact hρint
  · exact Hs_mem_net hHs' hQ hβQ
  · exact (harc _).2 (by rw [hHH]; exact hβJ)
  · exact Hs_mem_net hHs' hQ hαQ
  · exact (harc _).2 (by rw [hHH]; exact hαJ)
  · rw [r_Hs hHs', r_Hs hHs']
    linarith

end AhlbergHoffman.A2.PartF
