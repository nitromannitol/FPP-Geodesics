/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.MarkedCrossing.SigmaVarConstructionFibre
public import AhlbergHoffman.A2.PartF.Stmt.VarParamGraph

/-!
# Measurability on full sets of marked states

The current specification transfers full environment events to full sets of
marked states. Joint Borel profiles on those sets determine the crossing maps.
-/

@[expose] public section
open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux PartB.CornerFlux.Contour
namespace MarkedCrossingAux

/-- A measurable set containing all the marked states over almost every environment has full current measure. -/
theorem ae_mem_of_markedCurrent {P : Measure Config} {μ : PlaneNorm} {J : Chart} {O : OneSided}
    {Ms : ℝ} {Xb : Set (Config × Slope)} {D : MarkedVarData} {M : Measure (MarkedState D)}
    (hM : IsMarkedCurrent P μ J O Ms Xb D M) {U : Set (MarkedState D)}
    (hU : MeasurableSet U)
    (hfull : ∀ᵐ ω ∂P, ∀ ξ : MarkedState D, ξ.ω = ω →
      ξ.ρ ∈ jumpSetIntPlus P μ J O Ms Xb ω → ξ ∈ U) : ∀ᵐ ξ ∂M, ξ ∈ U := by
  apply mem_ae_iff.mpr
  change M Uᶜ = 0
  rw [hM _ hU.compl]
  rw [← lintegral_zero (μ := P)]
  apply lintegral_congr_ae
  filter_upwards [hfull] with ω hω
  unfold markedKernel
  rw [Measure.sum_apply _ hU.compl]
  apply ENNReal.tsum_eq_zero.mpr
  intro ρ
  rw [Measure.map_apply (measurable_marked_mk D ρ) hU.compl]
  apply measure_mono_null _ (currentMeasure_dirac_env_zero (D.lAt ρ) (D.bAt ρ) ω
    (measurableSet_singleton ω).compl (by simp))
  intro ξ hξ
  change ξ.ω ≠ ω
  intro heq
  exact hξ (hω ⟨ρ, ξ⟩ heq ρ.2)

/-- Measurability of the crossing data for a measurable family of profiles. -/
theorem measurable_profile_crossing_data {α : Type*} [MeasurableSpace α]
    (f : α → Vertex → ℝ) (s : α → ℝ) (p : α → Vertex × Fin 4)
    (hf : ∀ x, Measurable (fun a => f a x)) (hs : Measurable s) (hp : Measurable p) :
    Measurable (fun a => predData (f a) (s a) (p a)) ∧
    Measurable (fun a => succData (f a) (s a) (p a)) := by
  have hb (q : Vertex) : Measurable (fun a => bits (f a) (s a) q) := by
    apply measurable_pi_iff.mpr
    intro k
    apply measurable_to_bool
    convert measurableSet_lt hs (hf (corner q k)) using 1
    ext a
    simp only [bits, mem_preimage, mem_singleton_iff, decide_eq_true_eq, mem_ofPred_eq]
  have hm : Measurable (fun a => (a, p a)) := measurable_id.prodMk hp
  constructor
  · suffices hh : Measurable (fun a : α × (Vertex × Fin 4) => predData (f a.1) (s a.1) a.2) from hh.comp hm
    apply measurable_from_prod_countable_left
    rintro ⟨q, i⟩
    have hi := (measurable_of_countable (fun h : Fin 4 → Bool => partner h i)).comp (hb q)
    exact ((measurable_of_countable (fun k => q + step k)).comp hi).prodMk
      ((measurable_of_countable (fun k : Fin 4 => k + 2)).comp hi)
  · suffices hh : Measurable (fun a : α × (Vertex × Fin 4) => succData (f a.1) (s a.1) a.2) from hh.comp hm
    apply measurable_from_prod_countable_left
    rintro ⟨q, i⟩
    change Measurable (fun a => (q + step i, partner (bits (f a) (s a) (q + step i)) (i + 2)))
    exact measurable_const.prodMk
      ((measurable_of_countable (fun h : Fin 4 → Bool => partner h (i + 2))).comp (hb (q + step i)))

/-- Measurability on a measurable full set suffices for almost-everywhere measurability. -/
theorem aemeasurable_of_full_subtype {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [Nonempty β] {ν : Measure α} {U : Set α} (hU : MeasurableSet U)
    (hfull : ∀ᵐ a ∂ν, a ∈ U) {f : α → β} (hf : Measurable (fun a : U => f a)) :
    AEMeasurable f ν := by
  obtain ⟨g, hg, heq⟩ := (MeasurableEmbedding.subtype_coe hU).exists_measurable_extend hf
    (fun _ => inferInstance)
  apply hg.aemeasurable.congr
  filter_upwards [hfull] with a ha
  exact congrFun heq ⟨a, ha⟩

/-- Measurability of every power of a permutation on an invariant measurable subspace. -/
theorem measurable_perm_power_subtype {α : Type*} [MeasurableSpace α] (e : Equiv.Perm α)
    {U : Set α} (hfor : ∀ a ∈ U, e a ∈ U) (hback : ∀ a ∈ U, e.symm a ∈ U)
    (hm : Measurable (fun a : U => e a)) (hi : Measurable (fun a : U => e.symm a))
    (n : ℤ) : Measurable (fun a : U => (e ^ n) a) := by
  have hnat (f : Equiv.Perm α) (h : ∀ a ∈ U, f a ∈ U)
      (hfm : Measurable (fun a : U => f a)) (k : ℕ) :
      Measurable (fun a : U => (f ^ k) a) := by
    let g : U → U := fun a => ⟨f a, h a a.2⟩
    have hgm : Measurable g := hfm.subtype_mk
    have heq : ∀ k (a : U), (f ^ k) a = ((g^[k]) a).val := by
      intro k
      induction k with
      | zero => intro a; rfl
      | succ k ih =>
        intro a
        rw [pow_succ, Equiv.Perm.mul_apply, Function.iterate_succ_apply]
        exact ih (g a)
    simpa only [Function.comp_def, heq] using measurable_subtype_coe.comp (hgm.iterate k)
  cases n with
  | ofNat k =>
    change Measurable (fun a : U => (e ^ (k : ℤ)) a)
    simpa only [zpow_natCast] using hnat e hfor hm k
  | negSucc k =>
    simpa only [zpow_negSucc, ← inv_pow] using hnat e⁻¹ hback hi (k + 1)

end MarkedCrossingAux
end AhlbergHoffman.A2.PartF
