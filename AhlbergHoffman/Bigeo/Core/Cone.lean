/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Core.Omega

/-!
# Cones, confinement, confined bigeodesics, the events `R̃_z(H)` and `B(z)`

* `upperCone J z H`, `lowerCone J z H`: the closed convex cones
  `Q^±(z, H) = {w ∈ ℝ² : ±(w₂ - z₂) ≥ s_J |w₁ - z₁| - H}` in the chart coordinates.
* `Confined J ω z H`: every upper ray from `z` lies in `Q⁺(z, H)` and every lower ray from `z` lies in
  `Q⁻(z, H)`. This is a predicate on all rays, defined for every configuration. It is not the event
  `R̃_z(H)` on the whole space: the two agree on `Ω₀`, and they agree almost surely.
* `CanonicalData.tildeR S J z H`: the event `R̃_z(H)`: the canonical rays
  `G_{ρ_ℓ}(z)`, `G_{ρ_r}(z)` of the data `S` lie in `Q⁺(z, H)` and `G_{-ρ_ℓ}(z)`, `G_{-ρ_r}(z)` lie in
  `Q⁻(z, H)`; Borel (`IsCanonicalData.measurableSet_tildeR`).
* `confinedBigeodesics J DJ H₀ ω z`: the oriented (self-avoiding) bigeodesics `p` of `ω` through `p₀ = z`
  with arms `p^± ⊆ Q^±(z, H₀)` and upper label in `J \ D_J` (the set `𝓕_z(ω)`).
* `bigeoEvent Ω₀ J DJ H₀ z`: the event `B(z)`: `ω ∈ Ω₀` and
  there is an oriented bigeodesic through `z` with arms in `Q^±(z, H₀)` and upper label in `J \ D_J`.
  The event `B(z)` is `bigeoEvent S.Ω₀ J (S.DJ J) H₀ z` for the data `S` (`Core/Omega`) and a chart `J` of
  its family.
-/

@[expose] public section

open MeasureTheory Set

namespace AhlbergHoffman.Bigeo

variable {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)}

/-- The **upper cone** `Q⁺(z, H) = {w ∈ ℝ² : w₂ - z₂ ≥ s_J |w₁ - z₁| - H}` in chart coordinates
(display `eq:cones`, line 1204). -/
def upperCone (J : Chart μ D₀) (z : ℤ × ℤ) (H : ℝ) : Set Plane :=
  {w | J.s * |inner ℝ J.F.e₁ (w - toPlane z)| - H ≤ inner ℝ J.F.e₂ (w - toPlane z)}

/-- The **lower cone** `Q⁻(z, H) = {w ∈ ℝ² : -(w₂ - z₂) ≥ s_J |w₁ - z₁| - H}` in chart coordinates
(display `eq:cones`, line 1204). -/
def lowerCone (J : Chart μ D₀) (z : ℤ × ℤ) (H : ℝ) : Set Plane :=
  {w | J.s * |inner ℝ J.F.e₁ (w - toPlane z)| - H ≤ -inner ℝ J.F.e₂ (w - toPlane z)}

/-- **All-ray confinement at `z` with offset `H`**: every upper ray
from `z` lies in `Q⁺(z, H)` and every lower ray from `z` lies in `Q⁻(z, H)`. -/
def Confined (J : Chart μ D₀) (ω : Config) (z : ℤ × ℤ) (H : ℝ) : Prop :=
  (∀ g ∈ rays ω z, IsUpperRay J ω g → ∀ n, toPlane (g n) ∈ upperCone J z H) ∧
    ∀ g ∈ rays ω z, IsLowerRay J ω g → ∀ n, toPlane (g n) ∈ lowerCone J z H

/-- The **confined bigeodesics through `z`**, from which the selected bigeodesic is chosen: the oriented
self-avoiding bigeodesics `p` of `ω` with `p₀ = z`, arms `p^± ⊆ Q^±(z, H₀)` and upper label in `J \ D_J`. -/
def confinedBigeodesics (J : Chart μ D₀) (DJ : ChartPartition J) (H₀ : ℕ) (ω : Config)
    (z : ℤ × ℤ) : Set (ℤ → ℤ × ℤ) :=
  {g | Function.Injective g ∧ IsBigeodesic ω g ∧ g 0 = z ∧
    (∀ n : ℕ, toPlane (upperArm g n) ∈ upperCone J z H₀) ∧
    (∀ n : ℕ, toPlane (lowerArm g n) ∈ lowerCone J z H₀) ∧
    ∃ ρ ∈ J.arc \ DJ.all, BusemannLinearTo ω (upperArm g) ρ}

/-- **The event `B(z)`**: `ω ∈ Ω₀` and there is an oriented bigeodesic
through `z` with arms in `Q^±(z, H₀)` and upper label in `J \ D_J`. (The proof uses this event with
`Ω₀ = S.Ω₀` and the partitions `S.DJ J` of `Core/Omega`.) -/
def bigeoEvent (Ω₀ : Set Config) (J : Chart μ D₀) (DJ : ChartPartition J) (H₀ : ℕ) (z : ℤ × ℤ) :
    Set Config :=
  {ω | ω ∈ Ω₀ ∧ (confinedBigeodesics J DJ H₀ ω z).Nonempty}

/-- **The event `R̃_z(H)`** of the canonical data `S`: the canonical rays
`G_{ρ_ℓ}(z)`, `G_{ρ_r}(z)` lie in `Q⁺(z, H)` and `G_{-ρ_ℓ}(z)`, `G_{-ρ_r}(z)` lie in `Q⁻(z, H)`. -/
def CanonicalData.tildeR (S : CanonicalData μ D₀) (J : Chart μ D₀) (z : ℤ × ℤ) (H : ℝ) : Set Config :=
  {ω | (∀ n, toPlane (S.G J.ρl ω z n) ∈ upperCone J z H) ∧ (∀ n, toPlane (S.G J.ρr ω z n) ∈ upperCone J z H) ∧
    (∀ n, toPlane (S.G (-J.ρl) ω z n) ∈ lowerCone J z H) ∧ ∀ n, toPlane (S.G (-J.ρr) ω z n) ∈ lowerCone J z H}

theorem mem_upperCone {J : Chart μ D₀} {z : ℤ × ℤ} {H : ℝ} {w : Plane} :
    w ∈ upperCone J z H ↔
      J.s * |inner ℝ J.F.e₁ (w - toPlane z)| - H ≤ inner ℝ J.F.e₂ (w - toPlane z) :=
  Iff.rfl

theorem mem_lowerCone {J : Chart μ D₀} {z : ℤ × ℤ} {H : ℝ} {w : Plane} :
    w ∈ lowerCone J z H ↔
      J.s * |inner ℝ J.F.e₁ (w - toPlane z)| - H ≤ -inner ℝ J.F.e₂ (w - toPlane z) :=
  Iff.rfl

theorem upperCone_mono (J : Chart μ D₀) (z : ℤ × ℤ) {H H' : ℝ} (h : H ≤ H') :
    upperCone J z H ⊆ upperCone J z H' := fun _ hw => by
  rw [mem_upperCone] at hw ⊢; linarith

theorem lowerCone_mono (J : Chart μ D₀) (z : ℤ × ℤ) {H H' : ℝ} (h : H ≤ H') :
    lowerCone J z H ⊆ lowerCone J z H' := fun _ hw => by
  rw [mem_lowerCone] at hw ⊢; linarith

theorem Confined.mono {J : Chart μ D₀} {ω : Config} {z : ℤ × ℤ} {H H' : ℝ} (hc : Confined J ω z H)
    (h : H ≤ H') : Confined J ω z H' :=
  ⟨fun g hg hu n => upperCone_mono J z h (hc.1 g hg hu n),
    fun g hg hl n => lowerCone_mono J z h (hc.2 g hg hl n)⟩

theorem mem_bigeoEvent {Ω₀ : Set Config} {J : Chart μ D₀} {DJ : ChartPartition J} {H₀ : ℕ} {z : ℤ × ℤ}
    {ω : Config} :
    ω ∈ bigeoEvent Ω₀ J DJ H₀ z ↔ ω ∈ Ω₀ ∧ ∃ g, g ∈ confinedBigeodesics J DJ H₀ ω z :=
  Iff.rfl

/-- A confined bigeodesic through `z` is a bigeodesic: `B(z) ⊆ {∃ bigeodesic}`. -/
theorem bigeoEvent_subset (Ω₀ : Set Config) (J : Chart μ D₀) (DJ : ChartPartition J) (H₀ : ℕ)
    (z : ℤ × ℤ) : bigeoEvent Ω₀ J DJ H₀ z ⊆ bigeodesicEvent := by
  rintro ω ⟨-, g, hinj, hg, -⟩
  exact ⟨g, hinj, hg⟩

theorem bigeoEvent_subset_Ω₀ (Ω₀ : Set Config) (J : Chart μ D₀) (DJ : ChartPartition J) (H₀ : ℕ)
    (z : ℤ × ℤ) : bigeoEvent Ω₀ J DJ H₀ z ⊆ Ω₀ := fun _ h => h.1

theorem mem_tildeR {S : CanonicalData μ D₀} {J : Chart μ D₀} {z : ℤ × ℤ} {H : ℝ} {ω : Config} :
    ω ∈ S.tildeR J z H ↔
      (∀ n, toPlane (S.G J.ρl ω z n) ∈ upperCone J z H) ∧ (∀ n, toPlane (S.G J.ρr ω z n) ∈ upperCone J z H) ∧
        (∀ n, toPlane (S.G (-J.ρl) ω z n) ∈ lowerCone J z H) ∧
          ∀ n, toPlane (S.G (-J.ρr) ω z n) ∈ lowerCone J z H :=
  Iff.rfl

/-- `R̃_z(H)` is a Borel event: the canonical families at `±ρ_ℓ, ±ρ_r ∈ D₀ ⊆ Q_all`
are measurable. -/
theorem IsCanonicalData.measurableSet_tildeR {P : Measure Config} {S : CanonicalData μ D₀}
    (hS : IsCanonicalData P μ D₀ S) (J : Chart μ D₀) (z : ℤ × ℤ) (H : ℝ) :
    MeasurableSet (S.tildeR J z H) := by
  have hm : ∀ γ ∈ D₀, ∀ A : Set Plane, MeasurableSet {ω : Config | ∀ n, toPlane (S.G γ ω z n) ∈ A} :=
    fun γ hγ A => by
      rw [ofPred_forall]
      exact MeasurableSet.iInter fun n =>
        ((hS.canonicalTree (CanonicalData.mem_Qall_of_mem_D₀ hγ)).2.2.2.1 z n)
          (Set.to_countable (toPlane ⁻¹' A)).measurableSet
  have hl := hS.chartBase.2.2.1 _ J.ρl_mem
  have hr := hS.chartBase.2.2.1 _ J.ρr_mem
  exact (hm _ J.ρl_mem _).inter ((hm _ J.ρr_mem _).inter ((hm _ hl _).inter (hm _ hr _)))

end AhlbergHoffman.Bigeo
