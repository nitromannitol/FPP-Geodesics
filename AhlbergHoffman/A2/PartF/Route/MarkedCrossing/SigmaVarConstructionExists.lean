/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.MarkedCrossing.SigmaVarConstructionCoordinate

/-! # Existence of the marked current from the Borel slope enumeration -/

@[expose] public section
open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux PartB.CornerFlux.Contour OneCorner
namespace MarkedCrossingAux

/-- An injective enumeration reindexes the sum over every subfamily. -/
theorem tsum_enumeration_subfamily {α : Type*} {S J : Set α} (hSJ : S ⊆ J)
    (dom : ℕ → Prop) (r : ℕ → α) (henum : ∀ a, a ∈ J ↔ ∃ m, dom m ∧ r m = a)
    (hinj : ∀ m n, dom m → dom n → r m = r n → m = n) (f : α → ℝ≥0∞) :
    (∑' a : S, f a) = ∑' m : ℕ, {m | dom m ∧ r m ∈ S}.indicator (fun m => f (r m)) m := by
  classical
  let g : {m : ℕ // dom m ∧ r m ∈ S} → S := fun m => ⟨r m, m.2.2⟩
  have hg : Function.Bijective g := by
    constructor
    · intro m n h
      exact Subtype.ext (hinj m n m.2.1 n.2.1 (congrArg Subtype.val h))
    · intro a
      obtain ⟨m, hm, heq⟩ := (henum a).mp (hSJ a.2)
      exact ⟨⟨m, hm, heq.symm ▸ a.2⟩, Subtype.ext heq⟩
  calc _ = ∑' m : {m : ℕ // dom m ∧ r m ∈ S}, f (r m) :=
          (Equiv.ofBijective g hg |>.tsum_eq (fun a : S => f a)).symm
       _ = _ := tsum_subtype {m : ℕ | dom m ∧ r m ∈ S} (fun m => f (r m))

end MarkedCrossingAux

open MarkedCrossingAux

theorem Route.F800 (hF534 : Stmt.F534) (hF735 : Stmt.F735) (hF742 : Stmt.F742) : Stmt.F800 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc A₀ Ms _ _ H₀ _ _ X _ R _ Q₀ _ Xb hXb D hD
  classical
  obtain ⟨E, hmE, hzE, hW, _, hprof, _⟩ := hF742 P hP hμ hQ hC hJ hO Ms Xb hXb.1 D hD
  obtain ⟨E₀, hm₀, hz₀, hgraph⟩ := hF735 P hP hμ hQ hC hJ hO Ms Xb hXb.1
  obtain ⟨Ω, dom, r, _, hΩ, hdom, hr, henum⟩ := hF534 P hP hμ hQ hC hJ hO
  let W := {q : Config × Slope × ℝ | q.1 ∈ E ∧ q.2.1 ∈ jumpSetIntPlus P μ J O Ms Xb q.1 ∧
    0 < q.2.2 ∧ q.2.2 < D.L q.1 q.2.1}
  have hext (x : Vertex) := (MeasurableEmbedding.subtype_coe hW).exists_measurable_extend
    (hprof x) (fun _ => (inferInstance : Nonempty ℝ))
  choose v hvm hveq using hext
  let f : Config × Slope × ℝ → Vertex → ℝ := fun q x => v x q
  have hf : ∀ x, Measurable (fun q => f q x) := hvm
  have hfeq (q : Config × Slope × ℝ) (hq : q ∈ W) (x : Vertex) :
      f q x = Profile (D.bAt q.2.1) q.1 q.2.2 x := congrFun (hveq x) ⟨q, hq⟩
  apply exists_measure_lintegral P (markedKernel P μ J O Ms Xb D)
  intro A hA
  change ∃ B, MeasurableSet B ∧ MarkedState.coord ⁻¹' B = A at hA
  obtain ⟨B, hB, rfl⟩ := hA
  let j : Config × Slope → ℝ≥0∞ := fun q =>
    ∑ i : Fin 4, (volume.prod volume) (Prod.mk q ⁻¹' outgoingCoordinateSet W f B i)
  have hj : Measurable j := by
    apply Finset.measurable_sum
    intro i hi
    exact measurable_measure_prodMk_left (measurableSet_outgoingCoordinateSet hW hf hB i)
  let V : ℕ → Set Config := fun m => dom m ∩
    (fun ω => (ω, r m ω)) ⁻¹' {p : Config × Slope | p.1 ∈ E₀ ∧ p.2 ∈ jumpSetIntPlus P μ J O Ms Xb p.1}
  have hV m : MeasurableSet (V m) := (hdom m).inter
    (hgraph.preimage (measurable_id.prodMk (hr m)))
  have hmeas : Measurable (fun ω => ∑' m : ℕ, (V m).indicator (fun ω => j (ω, r m ω)) ω) :=
    Measurable.tsum fun m => (hj.comp (measurable_id.prodMk (hr m))).indicator (hV m)
  apply hmeas.aemeasurable.congr
  filter_upwards [mem_ae_iff.mpr hzE, mem_ae_iff.mpr hz₀, hΩ] with ω hω hω₀ hωΩ
  have hslice (ρ : Slope) (hρ : ρ ∈ jumpSetIntPlus P μ J O Ms Xb ω) :
      ((currentMeasure (Measure.dirac ω) (D.lAt ρ) (D.bAt ρ)).map (MarkedState.mk (D := D) ρ))
        (MarkedState.coord ⁻¹' B) = j (ω, ρ) := by
    apply marked_slice_coordinate_apply D ω ρ _ _ hB
    · intro t
      exact ⟨fun h => ⟨h.2.2.1, h.2.2.2⟩, fun h => ⟨hω, hρ, h.1, h.2⟩⟩
    · intro t ht x
      exact hfeq (ω, ρ, t) ⟨hω, hρ, ht⟩ x
  have hk : markedKernel P μ J O Ms Xb D ω (MarkedState.coord ⁻¹' B) =
      ∑' ρ : jumpSetIntPlus P μ J O Ms Xb ω, j (ω, ρ) := by
    rw [markedKernel, Measure.sum_apply _ ((measurable_marked_coord D) hB)]
    exact tsum_congr fun ρ => hslice ρ ρ.2
  rw [hk, tsum_enumeration_subfamily (jumpSetIntPlus_subset_jumpSet P μ J O Ms Xb ω)
    (fun m => ω ∈ dom m) (fun m => r m ω)
    (fun a => by rw [(henum ω hωΩ).1]; rfl) (henum ω hωΩ).2 (fun ρ => j (ω, ρ))]
  apply tsum_congr
  intro m
  by_cases hm : ω ∈ dom m ∧ r m ω ∈ jumpSetIntPlus P μ J O Ms Xb ω
  · rw [indicator_of_mem (show m ∈ {n : ℕ | ω ∈ dom n ∧ r n ω ∈ jumpSetIntPlus P μ J O Ms Xb ω} from hm), indicator_of_mem (show ω ∈ V m from ⟨hm.1, hω₀, hm.2⟩)]
  · rw [indicator_of_notMem (show m ∉ {n : ℕ | ω ∈ dom n ∧ r n ω ∈ jumpSetIntPlus P μ J O Ms Xb ω} from hm), indicator_of_notMem (show ω ∉ V m from fun h => hm ⟨h.1, h.2.2⟩)]

end AhlbergHoffman.A2.PartF
