/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.VarParam.Omega5Chain
public import AhlbergHoffman.A2.PartB.CornerFlux.Variation.Final
public import AhlbergHoffman.A2.Core.Metric

/-!
# Continuous extension and affine filling of the variation parameters

Factor cocycles through their finite variation
values, extend the Lipschitz coordinates, and fill the complementary intervals.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace VarParamAux

theorem exists_fixed_marked_extension {C : Canon} {J : Chart} {O : OneSided} {ω : Config} {ρ : Slope}
    (hmet : IsMetricConfig ω)
    (hE : C.G J.rStar ω 0 ∈ rays ω (C.G J.rStar ω 0 0))
    (hbounds : ∀ g ∈ varFamily C J O ω ρ,
      cutLE C J ω 0 (O.Gp ρ ω 0) g ∧ cutLE C J ω 0 g (O.Gm ρ ω 0))
    (hnodes : varLength C J O ω ρ ≠ ⊤ ∧
      varNodes C J O ω ρ ⊆ Icc 0 (varLength C J O ω ρ).toReal ∧
      0 ∈ varNodes C J O ω ρ ∧ (varLength C J O ω ρ).toReal ∈ varNodes C J O ω ρ) :
    ∃ b : ℝ → Cocycle,
      (∀ g (hg : g ∈ varFamily C J O ω ρ) t, varValue C J O ω ρ g = ENNReal.ofReal t →
        0 ≤ t → b t = rayCocycle ω g hg.1) ∧
      (∀ x y, ContinuousOn (fun t => b t x y) (varNodes C J O ω ρ)) ∧
      ∀ l r, l ∈ varNodes C J O ω ρ → r ∈ varNodes C J O ω ρ → l < r →
        Ioo l r ∩ varNodes C J O ω ρ = ∅ → ∀ t ∈ Icc l r, ∀ x y,
          b t x y = (r-t)/(r-l)*b l x y + (t-l)/(r-l)*b r x y := by
  classical
  have hfinite (g) (hg : g ∈ varFamily C J O ω ρ) : varValue C J O ω ρ g ≠ ⊤ :=
    ne_top_of_le_ne_top hnodes.1 (varValue_mono_upper (hbounds g hg).2)
  choose g hg hv using fun t : varValues C J O ω ρ => t.2.2
  let B : ℝ → Cocycle := fun t => if ht : t ∈ varValues C J O ω ρ then
    rayCocycle ω (g ⟨t, ht⟩) (hg ⟨t, ht⟩).1 else fun _ _ => 0
  have hB (t) (ht : t ∈ varValues C J O ω ρ) :
      B t = rayCocycle ω (g ⟨t, ht⟩) (hg ⟨t, ht⟩).1 := by
    dsimp only [B]
    rw [dite_eq_left ht]
  have hat (f) (hf : f ∈ varFamily C J O ω ρ) t
      (he : varValue C J O ω ρ f = ENNReal.ofReal t) (ht : 0 ≤ t) : B t = rayCocycle ω f hf.1 := by
    have htv : t ∈ varValues C J O ω ρ := ⟨ht, f, hf, he⟩
    rw [hB t htv]
    exact rayCocycle_eq_of_varValue_eq hmet hE (hg _) hf (hbounds _ (hg _)).1
      (hbounds _ hf).1 (hfinite f hf) ((hv _).trans he.symm)
  have hadd : ∀ t ∈ varValues C J O ω ρ, Additive (B t) := by
    intro t ht x y z
    rw [hB t ht]
    dsimp [rayCocycle]
    ring
  have hdom : ∀ t ∈ varValues C J O ω ρ, IsDominated ω (B t) := by
    intro t ht
    rw [hB t ht]
    exact isDominated_of_isBusemann (isBusemann_rayCocycle (hg _).1)
  have hedge : ∀ e u v, u ∈ varValues C J O ω ρ → v ∈ varValues C J O ω ρ →
      |edgeValue (B u) e - edgeValue (B v) e| ≤ (edgeCoeff e)⁻¹ * |u-v| := by
    intro e u v hu hv'
    rw [hB u hu, hB v hv']
    have key {a b : Ray} (ha : a ∈ varFamily C J O ω ρ) (hb : b ∈ varFamily C J O ω ρ)
        {s t : ℝ} (hs : varValue C J O ω ρ a = ENNReal.ofReal s)
        (ht : varValue C J O ω ρ b = ENNReal.ofReal t) (hs0 : 0 ≤ s) (ht0 : 0 ≤ t)
        (hab : cutLE C J ω 0 a b) :
        |edgeValue (rayCocycle ω a ha.1) e - edgeValue (rayCocycle ω b hb.1) e| ≤
          (edgeCoeff e)⁻¹ * |s-t| := by
      have h := edge_sub_le_varValue_sub ha hb (hbounds a ha).1 hab (hfinite b hb) e
      rw [hs, ht, ENNReal.toReal_ofReal hs0, ENNReal.toReal_ofReal ht0, abs_sub_comm] at h
      rw [inv_mul_eq_div]
      apply (le_div_iff₀ (edgeCoeff_pos e)).2
      rw [mul_comm]
      exact h.trans (by rw [abs_sub_comm]; exact le_abs_self _)
    rcases PartD.endsLE_or_endsLT hmet hE (hg ⟨u, hu⟩).1 (hg ⟨v, hv'⟩).1 with h | h
    · exact key (hg _) (hg _) (hv _) (hv _) hu.1 hv'.1 h
    · have hk := key (hg ⟨v, hv'⟩) (hg ⟨u, hu⟩) (hv ⟨v, hv'⟩) (hv ⟨u, hu⟩) hv'.1 hu.1 h.endsLE
      rw [abs_sub_comm v u] at hk
      rw [abs_sub_comm]
      exact hk
  obtain ⟨F, hcont, hFB, -, -⟩ := exists_continuous_cocycle_extension hadd hdom hedge
  let b := fillCocycle (varNodes C J O ω ρ) F 0 (varLength C J O ω ρ).toReal
  have hfill (t) (ht : t ∈ varNodes C J O ω ρ) : b t = F t :=
    fillCocycle_eq_of_mem ht (hnodes.2.1 ht)
  refine ⟨b, ?_, ?_, ?_⟩
  · intro f hf t he ht
    have htv : t ∈ varValues C J O ω ρ := ⟨ht, f, hf, he⟩
    exact (hfill t (varValues_subset_varNodes C J O ω ρ htv)).trans ((hFB t htv).trans (hat f hf t he ht))
  · intro x y
    exact ((hcont x y).choose_spec.continuous.continuousOn).congr
      (fun t ht => congrArg (fun c => c x y) (hfill t ht))
  · intro l r hl hr hlr hgap t ht x y
    have he := fillCocycle_affine_on_gap (F := F) hnodes.2.1 hl hr hlr hgap ht
    change b t x y = _
    rw [hfill l hl, hfill r hr]
    exact congrArg (fun c => c x y) he

end VarParamAux
end AhlbergHoffman.A2.PartF
