/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.CornerFlux.Current.Mass
public import AhlbergHoffman.A2.PartB.CornerFlux.Current.Measure
public import AhlbergHoffman.A2.PartB.CornerFlux.Marked
public import AhlbergHoffman.A2.PartE.Infra.BoxWeight.Defs
public import AhlbergHoffman.Infra.RayGlue

/-!
# The fibre bound of the cell current and integrability on the current

In the proof that the corner end intervals are empty, the environment marginal of the cell current
is bounded by `4 W_{K_1} P` (the `L¹` weight estimate, in the cell formulation), and a
fibre bound against an `L²` density makes every `L²` function of the environment integrable on the
current.

* `currentMeasure_map_env_le`: `(π_Ω)_# M ≤ 4 · (W_{K_1} P)` for the cell current `M`;
* `integrable_comp_of_fibre_bound`: a fibre bound `M.map π ≤ c · (W P)` with `W, f ∈ L²(P)`,
  `W ≥ 0`, gives `f ∘ π ∈ L¹(M)`.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
open AhlbergHoffman AhlbergHoffman.A2 AhlbergHoffman.A2.PartB.CornerFlux

namespace AhlbergHoffman.A2.PartE

/-- Consecutive corners of the reference cell are adjacent in the grid. -/
private theorem currentFibre_adj (i : Fin 4) :
    grid.Adj (Contour.corner 0 i) (Contour.corner 0 (i + 1)) := by
  fin_cases i <;> simp [grid, SimpleGraph.fromRel_adj, Contour.corner]

/-- The edge of the reference cell joining the corners `i` and `i + 1`. -/
private def currentFibre_edge (i : Fin 4) : Edge :=
  ⟨s(Contour.corner 0 i, Contour.corner 0 (i + 1)), currentFibre_adj i⟩

private theorem currentFibre_edge_injective : Function.Injective currentFibre_edge := by
  intro i j h
  have h' := congrArg Subtype.val h
  fin_cases i <;> fin_cases j <;> simp_all [currentFibre_edge, Contour.corner]

private theorem currentFibre_isBoxEdge (i : Fin 4) : PartB.IsBoxEdge 1 (currentFibre_edge i) := by
  intro v hv
  fin_cases i <;> simp [currentFibre_edge, Contour.corner] at hv <;>
    rcases hv with rfl | rfl <;> simp

private theorem currentFibre_boxEdges_finite : {e : Edge | PartB.IsBoxEdge 1 e}.Finite := by
  have hS : ((Finset.Icc (-1 : ℤ) 1 ×ˢ Finset.Icc (-1 : ℤ) 1).sym2 :
      Set (Sym2 (ℤ × ℤ))).Finite := Finset.finite_toSet _
  refine (hS.preimage (f := Subtype.val) Subtype.val_injective.injOn).subset ?_
  intro e he
  simp only [mem_preimage, Finset.mem_coe, Finset.mem_sym2_iff]
  intro v hv
  have := he v hv
  simp [Finset.mem_product, abs_le] at this ⊢
  omega

private theorem currentFibre_passageTime_le (ω : Config) (i : Fin 4) :
    (passageTime ω (Contour.corner 0 i) (Contour.corner 0 (i + 1)) : ℝ) ≤
      (ω (currentFibre_edge i) : ℝ) := by
  have h := Glue.passageTime_le ω
    (SimpleGraph.Walk.cons (currentFibre_adj i) SimpleGraph.Walk.nil)
  rw [Glue.walkCost_cons] at h
  have h0 : walkCost ω (SimpleGraph.Walk.nil : grid.Walk (Contour.corner 0 (i + 1))
      (Contour.corner 0 (i + 1))) = 0 := by simp [walkCost]
  rw [h0, add_zero] at h
  exact_mod_cast h

private theorem currentFibre_sum_le (ω : Config) :
    ∑ i : Fin 4, (passageTime ω (Contour.corner 0 i) (Contour.corner 0 (i + 1)) : ℝ) ≤
      edgeBoxWeight 1 ω := by
  refine (Finset.sum_le_sum fun i _ => currentFibre_passageTime_le ω i).trans ?_
  unfold edgeBoxWeight
  rw [finsum_mem_eq_finite_toFinset_sum _ currentFibre_boxEdges_finite]
  rw [← Finset.sum_image (f := fun e : Edge => (ω e : ℝ))
    (fun i _ j _ h => currentFibre_edge_injective h)]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun e _ _ => (ω e).coe_nonneg
  intro e he
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 he
  exact currentFibre_boxEdges_finite.mem_toFinset.2 (currentFibre_isBoxEdge i)

private theorem currentFibre_slab_le {Ga Gb : Config → Vertex → Ray}
    {L : Config → ℝ} {B : Config → ℝ → Cocycle} {τ : Config → ℕ → ℝ}
    {σ : Config → ℕ → Ray} {Ba Bb : Config → Cocycle} {ω : Config}
    (hd : ∀ x y, Measurable (fun p : Config × ℝ => deriv (fun r => B p.1 r x y) p.2))
    (hL : Measurable L)
    (hω : VariationPath ω Ga Gb (L ω) (B ω) (τ ω) (σ ω) (Ba ω) (Bb ω)) (i : Fin 4) :
    Marked.slab L ω (Prod.mk ω ⁻¹' OutSet L B i) ≤
      ENNReal.ofReal (4 * (passageTime ω (Contour.corner 0 i) (Contour.corner 0 (i + 1)) : ℝ)) := by
  have hO := measurableSet_outSet hd hL i
  have hmeas : ∀ x, Measurable (fun t => Profile B ω t x) := fun x =>
    (hd 0 x).comp measurable_prodMk_left
  refine le_trans ?_ (Cur.lintegral_abs_profile_le hω hmeas (Contour.corner 0 i)
    (Contour.corner 0 (i + 1)))
  unfold Marked.slab
  rw [Measure.prod_apply (measurable_prodMk_left hO)]
  refine lintegral_mono fun t => ?_
  calc volume (Prod.mk t ⁻¹' (Prod.mk ω ⁻¹' OutSet L B i))
      ≤ volume (Ioo (Profile B ω t (Contour.corner 0 (i + 1)))
          (Profile B ω t (Contour.corner 0 i))) := by
        refine measure_mono fun s hs => ?_
        exact ⟨hs.2.2.2, hs.2.2.1⟩
    _ ≤ _ := by
        rw [Real.volume_Ioo]
        exact ENNReal.ofReal_le_ofReal (neg_le_abs _ |>.trans' (by linarith))

private theorem currentFibre_pull_eq {L : Config → ℝ} {B : Config → ℝ → Cocycle} (i : Fin 4)
    (E : Set Config) :
    pull i (crossingEnvironment L B ⁻¹' E) = OutSet L B i ∩ Prod.fst ⁻¹' E := by
  ext p
  rw [mem_pull]
  constructor
  · rintro ⟨h, hE⟩
    exact ⟨h, hE⟩
  · rintro ⟨h, hE⟩
    exact ⟨h, hE⟩

/-- The fibre bound `(π_Ω)_# M ≤ 4 · (W_{K_1} P)` for the cell current `M`. -/
theorem currentMeasure_map_env_le (P : Measure Config) [IsProbabilityMeasure P]
    {Ga Gb : Config → Vertex → Ray}
    {L : Config → ℝ} {B : Config → ℝ → Cocycle} {τ : Config → ℕ → ℝ}
    {σ : Config → ℕ → Ray} {Ba Bb : Config → Cocycle}
    (hfam : MeasurablePathFamily P L B τ σ Ba Bb)
    (hpath : ∀ᵐ ω ∂P, VariationPath ω Ga Gb (L ω) (B ω) (τ ω) (σ ω) (Ba ω) (Bb ω)) :
    (currentMeasure P L B).map (crossingEnvironment L B) ≤
      (4 : ℝ≥0∞) • P.withDensity (fun ω => ENNReal.ofReal (edgeBoxWeight 1 ω)) := by
  have hd := hfam.deriv_measurable
  have hL := hfam.length_measurable
  refine Measure.le_iff.2 fun E hE => ?_
  have hA : MeasurableSet (crossingEnvironment L B ⁻¹' E) :=
    measurable_crossingEnvironment hE
  rw [Measure.map_apply measurable_crossingEnvironment hE, currentMeasure_apply P hd hL hA,
    Measure.smul_apply, withDensity_apply _ hE, smul_eq_mul]
  have hpull : ∀ i, MeasurableSet (pull i (crossingEnvironment L B ⁻¹' E)) := fun i =>
    measurableSet_pull hd hL i hA
  simp_rw [Marked.levelMeasure_apply hL (hpull _)]
  rw [← lintegral_finsetSum _ fun i _ => Marked.measurable_slab_section hL (hpull i),
    ← lintegral_const_mul' _ _ (by simp), ← lintegral_indicator hE]
  refine lintegral_mono_ae ?_
  filter_upwards [hpath] with ω hω
  by_cases hωE : ω ∈ E
  · rw [indicator_of_mem hωE]
    have h1 : ∀ i : Fin 4, Marked.slab L ω (Prod.mk ω ⁻¹' pull i (crossingEnvironment L B ⁻¹' E)) ≤
        ENNReal.ofReal (4 * (passageTime ω (Contour.corner 0 i) (Contour.corner 0 (i + 1)) : ℝ)) :=
      fun i => le_trans (measure_mono (by
        rw [currentFibre_pull_eq]
        intro y hy
        exact hy.1)) (currentFibre_slab_le hd hL hω i)
    refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity), ← ENNReal.ofReal_ofNat 4,
      ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (currentFibre_sum_le ω) (by norm_num)
  · rw [indicator_of_notMem hωE]
    have : ∀ i : Fin 4, Prod.mk ω ⁻¹' pull i (crossingEnvironment L B ⁻¹' E) = ∅ := by
      intro i
      rw [currentFibre_pull_eq]
      ext y
      simp [hωE]
    simp [this]

/-- A fibre bound and two `L²` functions give integrability on the current. -/
theorem integrable_comp_of_fibre_bound {Z : Type*} [MeasurableSpace Z] {M : Measure Z}
    {P : Measure Config} [IsProbabilityMeasure P] {π : Z → Config} (hπ : Measurable π)
    {c : ℝ≥0∞} (hc : c ≠ ⊤) {W f : Config → ℝ} (hW : MemLp W 2 P) (hf : MemLp f 2 P)
    (hW0 : 0 ≤ W)
    (hfibre : M.map π ≤ c • P.withDensity (fun ω => ENNReal.ofReal (W ω))) :
    Integrable (fun ξ => f (π ξ)) M := by
  have hac : M.map π ≪ P :=
    (Measure.absolutelyContinuous_of_le hfibre).trans
      (Measure.smul_absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _))
  have hfm : AEStronglyMeasurable f (M.map π) := hf.aestronglyMeasurable.mono_ac hac
  refine ⟨hfm.comp_aemeasurable hπ.aemeasurable, ?_⟩
  have hfW : Integrable (f * W) P := hf.integrable_mul hW
  have hdens : AEMeasurable (fun ω => ENNReal.ofReal (W ω)) P := hW.aemeasurable.ennreal_ofReal
  unfold HasFiniteIntegral
  rw [← lintegral_map' hfm.enorm hπ.aemeasurable]
  calc ∫⁻ y, ‖f y‖ₑ ∂(M.map π)
      ≤ ∫⁻ y, ‖f y‖ₑ ∂(c • P.withDensity (fun ω => ENNReal.ofReal (W ω))) :=
        lintegral_mono' hfibre le_rfl
    _ = c * ∫⁻ y, ‖f y‖ₑ * ENNReal.ofReal (W y) ∂P := by
        rw [lintegral_smul_measure, lintegral_withDensity_eq_lintegral_mul₀ hdens
          hf.aestronglyMeasurable.enorm, smul_eq_mul]
        exact congrArg (c * ·) (lintegral_congr fun y => by simp [mul_comm])
    _ < ⊤ := by
        refine ENNReal.mul_lt_top hc.lt_top ?_
        have := hfW.2
        unfold HasFiniteIntegral at this
        refine lt_of_eq_of_lt (lintegral_congr fun y => ?_) this
        simp [enorm_mul, Real.enorm_of_nonneg (hW0 y)]

end AhlbergHoffman.A2.PartE
