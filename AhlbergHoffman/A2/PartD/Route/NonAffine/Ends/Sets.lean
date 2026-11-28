/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartD.Route.NonAffine.Ends.Measurable
public import AhlbergHoffman.A2.PartD.Route.NonAffine.Ends.Lusin

/-!
# The code of the interval sets `𝓘_k` and the closed constraint sets

The map `ω ↦ (Q ↦ 1{Cyl_0(Q) ∩ [G_a(0), G_b(0)] ≠ ∅})` into `{0,1}^{finite paths}` is almost everywhere
measurable (the sets are universally measurable), and the sets
`F_k = {(χ, (b, d)) | χ(d-path prefix of length k) = 1}` are closed (clopen) in the product with the
space of cocycle/arrow pairs.
-/

@[expose] public section

open MeasureTheory Filter Topology Set

namespace AhlbergHoffman.A2.PartD

/-- The space of `{0,1}`-valued indicators on finite paths. -/
abbrev EndsIccCode : Type := List (ℤ × ℤ) → Bool

open Classical in
/-- The indicator of `𝓘(ω) = {Q | Cyl_0(Q) ∩ [G_a(0), G_b(0)] ≠ ∅}`. -/
noncomputable def endsIccCode (Ga Gb : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (ω : Config) : EndsIccCode :=
  fun Q => decide (∃ g ∈ cyl ω 0 Q, EndsIcc (Ga ω 0) (Gb ω 0) g)

theorem aemeasurable_endsIccCode (P : Measure Config) [IsProbabilityMeasure P]
    {Ga Gb : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGa : ∀ x k, Measurable fun ω => Ga ω x k)
    (hGb : ∀ x k, Measurable fun ω => Gb ω x k) : AEMeasurable (endsIccCode Ga Gb) P := by
  refine aemeasurable_pi_iff.2 fun Q => ?_
  obtain ⟨t, hts, htm, hae⟩ := (nullMeasurableSet_cyl_endsIcc P hGa hGb Q).exists_measurable_subset_ae_eq
  classical
  refine ⟨fun ω => decide (ω ∈ t), ?_, ?_⟩
  · exact measurable_to_bool (by
      have : (fun ω => decide (ω ∈ t)) ⁻¹' {true} = t := by ext ω; simp
      rw [this]; exact htm)
  · filter_upwards [hae] with ω h
    exact decide_eq_decide.2 (Iff.of_eq h).symm

private theorem endsIccSets_continuous_apply_comp {X D E : Type*} [TopologicalSpace X]
    [TopologicalSpace D] [DiscreteTopology D] [TopologicalSpace E] {g : X → D → E}
    (hg : Continuous g) {φ : X → D} (hφ : Continuous φ) : Continuous fun x => g x (φ x) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  have hn : ∀ᶠ x in 𝓝 x₀, φ x = φ x₀ :=
    (hφ.tendsto x₀).eventually ((isOpen_discrete {φ x₀}).mem_nhds rfl)
  have h1 : ContinuousAt (fun x => g x (φ x₀)) x₀ := ((continuous_apply (φ x₀)).comp hg).continuousAt
  exact h1.congr (hn.mono fun x hx => by simp [hx])

theorem continuous_endsIccSets_arrowPath (j : ℕ) :
    Continuous fun d : ℤ × ℤ → ℤ × ℤ => arrowPath d 0 j := by
  induction j with
  | zero => exact continuous_const
  | succ j ih =>
    simp only [arrowPath_succ]
    exact ih.add (endsIccSets_continuous_apply_comp continuous_id ih)

theorem isClosed_endsIccSets_graph (k : ℕ) :
    IsClosed {z : EndsIccCode × CocycleSpace |
      z.1 (pathPrefix (arrowPath z.2.2 0) k) = true} := by
  have hc : Continuous fun y : CocycleSpace => fun i : Fin k => arrowPath y.2 0 (i + 1) :=
    continuous_pi fun i => (continuous_endsIccSets_arrowPath _).comp continuous_snd
  have hE : Continuous fun p : EndsIccCode × (Fin k → ℤ × ℤ) => p.1 ((List.finRange k).map p.2) :=
    continuous_prod_of_discrete_right.2 fun w =>
      continuous_apply (List.map w (List.finRange k))
  have hF : Continuous fun z : EndsIccCode × CocycleSpace =>
      z.1 ((List.finRange k).map fun i : Fin k => arrowPath z.2.2 0 (i + 1)) :=
    hE.comp (continuous_fst.prodMk (hc.comp continuous_snd))
  have heq : ∀ d : ℤ × ℤ → ℤ × ℤ, pathPrefix (arrowPath d 0) k =
      (List.finRange k).map fun i : Fin k => arrowPath d 0 (i + 1) := by
    intro d
    unfold pathPrefix
    apply List.ext_getElem <;> simp
  simp only [heq]
  exact isClosed_singleton.preimage hF

end AhlbergHoffman.A2.PartD
