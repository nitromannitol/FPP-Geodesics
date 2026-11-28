/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Part1.Obligations.Charts
public import AhlbergHoffman.Bigeo.Part1.TildeRAux

/-!
# Measurable confinement events (step 2 of `exceptional_countable_cover`)

The Borel event `R'_z(H)` that the canonical rays of labels `±ρ_ℓ, ±ρ_r` from `z` lie in the cones of
offset `H`, and its almost-sure equivalence with the all-ray confinement `Confined J ω z H` (as in
`ae_mem_tildeR_iff_confined`).
-/

@[expose] public section

open MeasureTheory Set

namespace AhlbergHoffman.Bigeo.Part1

open AhlbergHoffman

variable {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)}

/-- The event `R'_z(H)`: the canonical rays `Gl, Gr` (labels `ρ_ℓ, ρ_r`) lie in `Q⁺(z, H)` and `Gnl, Gnr`
(labels `-ρ_ℓ, -ρ_r`) lie in `Q⁻(z, H)`. -/
def confEvent (J : Chart μ D₀) (Gl Gr Gnl Gnr : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (z : ℤ × ℤ) (H : ℝ) :
    Set Config :=
  {ω | (∀ n, toPlane (Gl ω z n) ∈ upperCone J z H) ∧ (∀ n, toPlane (Gr ω z n) ∈ upperCone J z H) ∧
    (∀ n, toPlane (Gnl ω z n) ∈ lowerCone J z H) ∧ ∀ n, toPlane (Gnr ω z n) ∈ lowerCone J z H}

theorem measurableSet_confEvent (J : Chart μ D₀) {Gl Gr Gnl Gnr : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hl : ∀ x n, Measurable fun ω => Gl ω x n) (hr : ∀ x n, Measurable fun ω => Gr ω x n)
    (hnl : ∀ x n, Measurable fun ω => Gnl ω x n) (hnr : ∀ x n, Measurable fun ω => Gnr ω x n)
    (z : ℤ × ℤ) (H : ℝ) : MeasurableSet (confEvent J Gl Gr Gnl Gnr z H) := by
  have hm : ∀ G : Config → ℤ × ℤ → ℕ → ℤ × ℤ, (∀ x n, Measurable fun ω => G ω x n) →
      ∀ A : Set Plane, MeasurableSet {ω : Config | ∀ n, toPlane (G ω z n) ∈ A} :=
    fun G hG A => by
      rw [ofPred_forall]
      exact MeasurableSet.iInter fun n =>
        (hG z n) (Set.to_countable (toPlane ⁻¹' A)).measurableSet
  exact (hm _ hl _).inter ((hm _ hr _).inter ((hm _ hnl _).inter (hm _ hnr _)))

theorem ae_mem_confEvent_iff (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P)
    (hμ' : PlaneNorm) (hμ : IsShapeNorm P hμ') (D : Set (Plane →L[ℝ] ℝ)) (J : Chart hμ' D)
    {Ωl Ωr Ωnl Ωnr : Set Config} {Gl Gr Gnl Gnr : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hl : IsCanonicalTree P hμ' J.ρl Ωl Gl) (hr : IsCanonicalTree P hμ' J.ρr Ωr Gr)
    (hnl : IsCanonicalTree P hμ' (-J.ρl) Ωnl Gnl) (hnr : IsCanonicalTree P hμ' (-J.ρr) Ωnr Gnr) :
    ∀ᵐ ω ∂P, ∀ (z : ℤ × ℤ) (H : ℝ), 1 ≤ H →
      (ω ∈ confEvent J Gl Gr Gnl Gnr z H ↔ Confined J ω z H) := by
  have hae : ∀ {ρ : Plane →L[ℝ] ℝ} {Ω : Set Config} {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ},
      IsCanonicalTree P hμ' ρ Ω G → ∀ᵐ ω ∂P, ω ∈ Ω := fun h =>
    (mem_ae_iff_prob_eq_one h.1).2 h.2.1
  filter_upwards [confined_of_endpoints P hP hμ' hμ D J, ae_pos_and_existsUnique_geodesic P hP,
    hae hl, hae hr, hae hnl, hae hnr] with ω hC hpos h1 h2 h3 h4
  have T : ∀ {ρ : Plane →L[ℝ] ℝ} {Ω : Set Config} {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ},
      IsCanonicalTree P hμ' ρ Ω G → ω ∈ Ω → ∀ x : ℤ × ℤ, G ω x ∈ rays ω x ∧
        BusemannLinearTo ω (G ω x) ρ ∧ (∀ g ∈ rays ω x, BusemannLinearTo ω g ρ → g = G ω x) :=
    fun {ρ Ω G} h hω x => by
      have := (h.2.2.2.2.2 ω hω).1 x
      exact ⟨this.1, this.2.1, this.2.2.1⟩
  have inj : ∀ {ρ : Plane →L[ℝ] ℝ} {Ω : Set Config} {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ},
      IsCanonicalTree P hμ' ρ Ω G → ω ∈ Ω → ∀ x, Function.Injective (G ω x) :=
    fun h hω x => injective_of_isRay_of_pos hpos.1 (T h hω x).1.2
  intro z H hH
  constructor
  · rintro ⟨a, b, c, d⟩
    refine hC z H hH ?_ ?_
    · intro g hg hb
      rcases hb with hb | hb
      · rw [(T hl h1 z).2.2 g hg hb]; exact a
      · rw [(T hr h2 z).2.2 g hg hb]; exact b
    · intro g hg hb
      rcases hb with hb | hb
      · rw [(T hnl h3 z).2.2 g hg hb]; exact c
      · rw [(T hnr h4 z).2.2 g hg hb]; exact d
  · intro hc
    exact ⟨hc.1 _ (T hl h1 z).1 ⟨inj hl h1 z, (T hl h1 z).1.2, _, J.ρl_mem_arc, (T hl h1 z).2.1⟩,
      hc.1 _ (T hr h2 z).1 ⟨inj hr h2 z, (T hr h2 z).1.2, _, J.ρr_mem_arc, (T hr h2 z).2.1⟩,
      hc.2 _ (T hnl h3 z).1 ⟨inj hnl h3 z, (T hnl h3 z).1.2, _, J.ρl_mem_arc, (T hnl h3 z).2.1⟩,
      hc.2 _ (T hnr h4 z).1 ⟨inj hnr h4 z, (T hnr h4 z).1.2, _, J.ρr_mem_arc, (T hnr h4 z).2.1⟩⟩

end AhlbergHoffman.Bigeo.Part1
