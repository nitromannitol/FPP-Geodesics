/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.NoExtremal.CanonicalBigeodesicSites
public import AhlbergHoffman.A2.PartF.Route.TwoSided.EndsHeavy

/-!
# Sites and inverse for the reflected Palm data

The identities for the heavy objects under reflection transport horizontal
sets; the geometric reflection of the chart transports Palm membership.
-/

@[expose] public section
open MeasureTheory Filter Set
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux

/-- Horizontal reflection transports ordered sites and their inverse. -/
theorem Route.F567 (hF463 : Stmt.F463) (hF508 : Stmt.F508)
    (hF509 : Stmt.F509) : Stmt.F567 := by
  intro P _ hP μ hμ Q hQ C hC J hJ t₀ δ₀ γ hc H₀ hH₀ X hX
    Hv hHv Hr hHr Hc hHc Hs hHs J' hJl hJr C' hG _
  obtain ⟨hv, hr, he⟩ := TwoSidedAux.reflData_eq hHv hHr hHc
  have h0 : Hv 0 = 0 := by rw [hv]; rfl
  have hsym := isShapeNorm_symmetric P hP.symmetric hμ
  have hspace : ∀ ω ρ, (ω, ρ) ∈ palmSpace μ C' J' t₀ (H₀ : ℝ) ↔
      (Hc ω, Hs ρ) ∈ palmSpace μ C J t₀ (H₀ : ℝ) := by
    intro ω ρ
    have hs := hF463 P hP hμ hc Hv hHv Hr hHr Hc hHc Hs hHs C' hG J' hJl hJr ω 0
    change (_ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _)
    rw [TwoSidedAux.mem_int_Hs_iff hsym hHs hJl hJr, hs.2.1, hs.2.2.1, h0]
  have hset : ∀ ω ρ, horizontalSet μ C' J' t₀ (H₀ : ℝ) 0 ρ ω =
      Hv '' horizontalSet μ C J t₀ (H₀ : ℝ) 0 (Hs ρ) (Hc ω) := by
    intro ω ρ
    have hs := (hF463 P hP hμ hc Hv hHv Hr hHr Hc hHc Hs hHs C' hG J' hJl hJr ω 0).2.2.2
    ext v
    rw [mem_image]
    constructor
    · intro h
      refine ⟨Hv v, ?_, ?_⟩
      · simpa only [h0] using (hs (H₀ : ℝ) ρ v).1 h
      · simp only [hv, TwoSidedAux.gridHRefl_gridHRefl]
    · rintro ⟨w, hw, rfl⟩
      apply (hs (H₀ : ℝ) ρ (Hv w)).2
      simpa only [h0, hv, TwoSidedAux.gridHRefl_gridHRefl, TwoSidedAux.gridHRefl_zero] using hw
  have hshift : ∀ ω v, Hc (latticeShift (Hv v) ω) = latticeShift v (Hc ω) := by
    intro ω v
    rw [he, hv, PartA.configMap_latticeShift _ TwoSidedAux.gridHRefl_add,
      TwoSidedAux.gridHRefl_symm_eq, TwoSidedAux.gridHRefl_gridHRefl]
  have hpres : MeasurePreserving Hc P P := by
    rw [he]
    exact TwoSidedAux.measurePreserving_configMap_gridHRefl hP
  exact NoExtremalAux.exists_sites_inverse_of_symmetry hP Hc Hs Hv hpres h0
    (fun v => by rw [hHv]) (fun v => by simp [hHv]) hshift
    (Filter.Eventually.of_forall hspace) (Filter.Eventually.of_forall hset)
    (hF508 P hP hμ hQ hC hJ hc H₀ hH₀ hX)
    (hF509 P hP hμ hQ hC hJ hc H₀ hH₀ hX)

end AhlbergHoffman.A2.PartF
