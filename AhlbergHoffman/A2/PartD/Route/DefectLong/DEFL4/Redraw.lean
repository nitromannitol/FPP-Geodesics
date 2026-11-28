/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartD.Route.DefectLong.DEFL4.RedrawGeneric

/-!
# The redraw kernel and coalescence through joinings

The coordinates split as `Config ≃ᵐ (edges in H → ℝ≥0) × (other edges → ℝ≥0)`; the redraw kernel keeps
the `H`-part and redraws the rest from the regular conditional law (`RedrawGeneric`). The lattice shifts
by multiples of `τ` preserve `H`, so they act as a product symmetry. A third copy is glued to transfer
coalescence from the joining to any coupling.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory ENNReal NNReal

namespace AhlbergHoffman.A2.PartD

private theorem defl4_translate_mem_iff (H : Set (ℤ × ℤ)) (z : ℤ × ℤ)
    (hH : ∀ x, x + z ∈ H ↔ x ∈ H) (e : Edge) :
    edgeTranslate z e ∈ edgesIn H ↔ e ∈ edgesIn H := by
  show (∀ v ∈ Sym2.map (gridTranslate z) (e : Sym2 (ℤ × ℤ)), v ∈ H) ↔ ∀ v ∈ (e : Sym2 (ℤ × ℤ)), v ∈ H
  constructor
  · intro h u hu
    exact (hH u).1 (h _ (Sym2.mem_map.2 ⟨u, hu, rfl⟩))
  · intro h v hv
    obtain ⟨u, hu, rfl⟩ := Sym2.mem_map.1 hv
    exact (hH u).2 (h u hu)

private theorem defl4_fwd_translate (n t : ℤ × ℤ) (m : ℤ) (x : ℤ × ℤ) :
    x + m • tangent n ∈ fwdHalfPlane n t ↔ x ∈ fwdHalfPlane n t := by
  simp only [fwdHalfPlane, mem_halfPlane, Prod.fst_add, Prod.snd_add, tangent, smul_eq_mul,
    Prod.smul_mk]
  constructor <;> intro h <;> nlinarith [h]

/-- The measurable splitting of the configuration into the `H`-part and the rest. -/
private noncomputable def defl4Split (E : Set Edge) :
    Config ≃ᵐ (∀ _ : Subtype (· ∈ E), ℝ≥0) × ∀ _ : { e : Edge // ¬ e ∈ E }, ℝ≥0 := by
  classical
  exact MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Edge => ℝ≥0) (· ∈ E)

/-- **The conditional joining** (`exists_redrawKernel_proof`). -/
theorem exists_redrawKernel_proof (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {n : ℤ × ℤ} (t : ℤ × ℤ) : ∃ κ : Kernel Config Config, IsRedrawKernel P n t κ := by
  classical
  set E : Set Edge := edgesIn (fwdHalfPlane n t) with hE
  obtain ⟨κ, hmk, hdep, hag, hmarg, hswap, hshift⟩ := exists_redrawKernel_generic (defl4Split E) P
  refine ⟨κ, hmk, ?_, ?_, hmarg, hswap, ?_⟩
  · intro ω ω₁ h
    refine hdep ω ω₁ ?_
    funext ⟨e, he⟩
    exact h e he
  · refine Filter.Eventually.of_forall fun ω => ?_
    filter_upwards [hag ω] with y hy e he
    exact congrFun hy ⟨e, he⟩
  · intro m
    set z : ℤ × ℤ := m • tangent n with hz
    set σ : Edge ≃ Edge := (gridTranslate z).mapEdgeSet with hσ
    have hσE : ∀ e, e ∈ E ↔ σ e ∈ E := fun e =>
      (defl4_translate_mem_iff _ z (defl4_fwd_translate n t m) e).symm
    let T := MeasurableEquiv.arrowCongr' (Equiv.subtypeEquiv σ hσE).symm
      (MeasurableEquiv.refl ℝ≥0)
    let S := MeasurableEquiv.arrowCongr'
      (Equiv.subtypeEquiv (p := fun e => ¬ e ∈ E) (q := fun e => ¬ e ∈ E) σ
        (fun e => not_congr (hσE e))).symm (MeasurableEquiv.refl ℝ≥0)
    exact hshift (latticeShift z) T S (hP.ergodic.1 z) fun ω => rfl

private theorem defl4_coalesce_symm {g h : ℕ → ℤ × ℤ} (hgh : Coalesce g h) : Coalesce h g := by
  obtain ⟨i, j, hij⟩ := hgh
  exact ⟨j, i, fun k => (hij k).symm⟩

private theorem defl4_coalesce_trans {g h l : ℕ → ℤ × ℤ} (h1 : Coalesce g h) (h2 : Coalesce h l) :
    Coalesce g l := by
  obtain ⟨i, j, hij⟩ := h1
  obtain ⟨i', j', hij'⟩ := h2
  refine ⟨i + i', j' + j, fun k => ?_⟩
  have e1 := hij (i' + k)
  have e2 := hij' (j + k)
  have a1 : i + (i' + k) = i + i' + k := by omega
  have a2 : j + (i' + k) = i' + (j + k) := by omega
  have a3 : j' + (j + k) = j' + j + k := by omega
  rw [a1, a2] at e1
  rw [a3] at e2
  exact e1.trans e2

/-- **Transitivity through a third copy** (`ae_coalesce_of_joining_proof`). -/
theorem ae_coalesce_of_joining_proof (P : Measure Config) [IsProbabilityMeasure P] {n : ℤ × ℤ} {t : ℤ × ℤ}
    {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {κ : Kernel Config Config}
    (hκ : IsRedrawKernel P n t κ)
    (hQ : ∀ᵐ q ∂(P.compProd κ), Coalesce (G q.1 0) (G q.2 0)) (π : Measure (Config × Config))
    (h1 : π.map Prod.fst = P) (h2 : π.map Prod.snd = P)
    (hagree : ∀ᵐ p ∂π, ∀ e ∈ edgesIn (fwdHalfPlane n t), p.1 e = p.2 e) :
    ∀ᵐ p ∂π, Coalesce (G p.1 0) (G p.2 0) := by
  obtain ⟨hmk, hdep, -, -, -, -⟩ := hκ
  have : IsProbabilityMeasure (π.map Prod.fst) := by rw [h1]; infer_instance
  have : IsProbabilityMeasure π :=
    Measure.isProbabilityMeasure_of_map (f := Prod.fst) measurable_fst.aemeasurable
  let η : Kernel (Config × Config) Config := κ.comap Prod.fst measurable_fst
  let ρ : Measure ((Config × Config) × Config) := π ⊗ₘ η
  have hA : ρ.map (fun r => (r.1.1, r.2)) = P ⊗ₘ κ := by
    ext s hs
    have hm : Measurable fun r : (Config × Config) × Config => (r.1.1, r.2) := by fun_prop
    rw [Measure.map_apply hm hs, Measure.compProd_apply (hm hs), Measure.compProd_apply hs,
      ← h1, lintegral_map (Kernel.measurable_kernel_prodMk_left hs) measurable_fst]
    rfl
  have hB : ρ.map (fun r => (r.1.2, r.2)) = P ⊗ₘ κ := by
    ext s hs
    have hm : Measurable fun r : (Config × Config) × Config => (r.1.2, r.2) := by fun_prop
    rw [Measure.map_apply hm hs, Measure.compProd_apply (hm hs), Measure.compProd_apply hs,
      ← h2, lintegral_map (Kernel.measurable_kernel_prodMk_left hs) measurable_snd]
    refine lintegral_congr_ae ?_
    filter_upwards [hagree] with p hp
    have : κ p.1 = κ p.2 := hdep _ _ hp
    exact congrArg (fun m : Measure Config => m (Prod.mk p.2 ⁻¹' s)) this
  have hA' : ∀ᵐ r ∂ρ, Coalesce (G r.1.1 0) (G r.2 0) :=
    ae_of_ae_map (by fun_prop : Measurable fun r : (Config × Config) × Config => (r.1.1, r.2)).aemeasurable
      (by rw [hA]; exact hQ)
  have hB' : ∀ᵐ r ∂ρ, Coalesce (G r.1.2 0) (G r.2 0) :=
    ae_of_ae_map (by fun_prop : Measurable fun r : (Config × Config) × Config => (r.1.2, r.2)).aemeasurable
      (by rw [hB]; exact hQ)
  have hC : ∀ᵐ r ∂ρ, Coalesce (G r.1.1 0) (G r.1.2 0) := by
    filter_upwards [hA', hB'] with r ha hb
    exact defl4_coalesce_trans ha (defl4_coalesce_symm hb)
  have hD := Measure.ae_ae_of_ae_compProd hC
  filter_upwards [hD] with p hp
  exact hp.exists.choose_spec

end AhlbergHoffman.A2.PartD
