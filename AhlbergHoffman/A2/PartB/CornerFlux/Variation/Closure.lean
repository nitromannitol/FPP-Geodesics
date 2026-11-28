/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.CornerFlux.CommonLattice
public import AhlbergHoffman.A2.PartB.CornerFlux.Variation.IndexedVariation
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.Sequences

/-! # Continuous extension of the selected cocycle coordinates -/

@[expose] public section

open Set
open Filter
open scoped NNReal Topology

namespace AhlbergHoffman.A2.PartB.CornerFlux

/-- Taking closure adds no variation to a continuous real coordinate. -/
theorem eVariationOn_closure_le {s : Set ℝ} {F : ℝ → ℝ}
    (hF : ContinuousOn F (closure s)) : eVariationOn F (closure s) ≤ eVariationOn F s := by
  rw [eVariationOn.eVariationOn_eq_strictMonoOn]
  apply iSup_le
  rintro ⟨n, u, hum, hus⟩
  have hex (i : Fin (n + 1)) : ∃ v : ℕ → ℝ,
      (∀ k, v k ∈ s) ∧ Tendsto v atTop (𝓝 (u i)) :=
    mem_closure_iff_seq_limit.mp (hus i (Nat.le_of_lt_succ i.isLt))
  choose v hvs hv using hex
  have hf (i : Fin (n + 1)) : Tendsto (fun k => F (v i k)) atTop (𝓝 (F (u i))) :=
    (hF _ (hus i (Nat.le_of_lt_succ i.isLt))).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hv i)
        (Eventually.of_forall fun k => subset_closure (hvs i k)))
  have horder (i j : Fin (n + 1)) : ∀ᶠ k in atTop, i < j → v i k < v j k := by
    by_cases hij : i < j
    · exact ((hv i).eventually_lt (hv j)
        (hum (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt) hij)).mono
          (fun _ hk _ => hk)
    · exact Eventually.of_forall fun _ h => (hij h).elim
  have hmono : ∀ᶠ k in atTop, Monotone (fun i : Fin (n + 1) => v i k) := by
    filter_upwards [eventually_all.mpr fun i => eventually_all.mpr fun j => horder i j]
      with k hk
    exact (show StrictMono (fun i : Fin (n + 1) => v i k) from hk).monotone
  have hlim := tendsto_finsetSum (Finset.univ : Finset (Fin n))
    (fun i _ => (hf i.succ).edist (hf i.castSucc))
  have hle : (∑ i : Fin n, edist (F (u i.succ)) (F (u i.castSucc))) ≤
      eVariationOn F s :=
    le_of_tendsto hlim (hmono.mono fun k hk =>
      sum_fin_le_eVariationOn hk (fun i => hvs i k))
  simp only [Fin.val_succ, Fin.val_castSucc] at hle
  have hsum := Fin.sum_univ_eq_sum_range
    (fun i : ℕ => edist (F (u (i + 1))) (F (u i))) n
  exact hsum ▸ hle

/-- Edge-coordinate Lipschitz bounds control every cocycle coordinate, by
telescoping along a fixed finite lattice walk. -/
theorem exists_lipschitzOnWith_coordinate {B : ℝ → Cocycle} {s : Set ℝ}
    (hadd : ∀ t ∈ s, Additive (B t))
    (hedge : ∀ e u v, u ∈ s → v ∈ s →
      |edgeValue (B u) e - edgeValue (B v) e| ≤ (edgeCoeff e)⁻¹ * |u - v|)
    (x y : Vertex) : ∃ K : ℝ≥0, LipschitzOnWith K (fun t => B t x y) s := by
  have hadj {x y : Vertex} (hxy : grid.Adj x y) :
      ∃ K : ℝ≥0, ∀ u ∈ s, ∀ v ∈ s, |B u x y - B v x y| ≤ K * |u - v| := by
    obtain ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := exists_edgeIndex_of_adj hxy
    · exact ⟨⟨(edgeCoeff e)⁻¹, inv_nonneg.mpr (edgeCoeff_pos e).le⟩,
        fun u hu v hv => hedge e u v hu hv⟩
    · refine ⟨⟨(edgeCoeff e)⁻¹, inv_nonneg.mpr (edgeCoeff_pos e).le⟩, ?_⟩
      intro u hu v hv
      rw [(hadd u hu).reverse, (hadd v hv).reverse, neg_sub_neg, abs_sub_comm]
      exact hedge e u v hu hv
  have hwalk {x y : Vertex} (p : grid.Walk x y) :
      ∃ K : ℝ≥0, ∀ u ∈ s, ∀ v ∈ s, |B u x y - B v x y| ≤ K * |u - v| := by
    induction p with
    | nil =>
      refine ⟨0, ?_⟩
      intro u hu v hv
      simp only [(hadd u hu).self, (hadd v hv).self, sub_self, abs_zero,
        NNReal.coe_zero, zero_mul, le_refl]
    | @cons x y z hxy p ih =>
      obtain ⟨K₁, hK₁⟩ := hadj hxy
      obtain ⟨K₂, hK₂⟩ := ih
      refine ⟨K₁ + K₂, ?_⟩
      intro u hu v hv
      rw [(hadd u hu) x y z, (hadd v hv) x y z,
        show B u x y + B u y z - (B v x y + B v y z) =
          (B u x y - B v x y) + (B u y z - B v y z) by ring]
      exact (abs_add_le _ _).trans ((add_le_add (hK₁ u hu v hv) (hK₂ u hu v hv)).trans_eq
        (by simp only [NNReal.coe_add, add_mul]))
  have hconn : grid.Connected := by
    rw [Glue.grid_eq_squareLattice]
    exact Planar.squareLattice_connected
  obtain ⟨p⟩ := hconn.preconnected x y
  obtain ⟨K, hK⟩ := hwalk p
  exact ⟨K, LipschitzOnWith.of_dist_le_mul (by simpa only [Real.dist_eq] using hK)⟩

/-- The selected additive, dominated coordinates extend continuously to the
closed selected set. The original edge Lipschitz constants are retained there.
Values outside that closed set are used only to provide continuous ambient
representatives. -/
theorem exists_continuous_cocycle_extension {ω : Config} {B : ℝ → Cocycle} {s : Set ℝ}
    (hadd : ∀ t ∈ s, Additive (B t))
    (hdom : ∀ t ∈ s, IsDominated ω (B t))
    (hedge : ∀ e u v, u ∈ s → v ∈ s →
      |edgeValue (B u) e - edgeValue (B v) e| ≤ (edgeCoeff e)⁻¹ * |u - v|) :
    ∃ F : ℝ → Cocycle,
      (∀ x y, ∃ K : ℝ≥0, LipschitzWith K (fun t => F t x y)) ∧
      (∀ t ∈ s, F t = B t) ∧
      (∀ t ∈ closure s, Additive (F t) ∧ IsDominated ω (F t)) ∧
      ∀ e, LipschitzOnWith
        ⟨(edgeCoeff e)⁻¹, inv_nonneg.mpr (edgeCoeff_pos e).le⟩
        (fun t => edgeValue (F t) e) (closure s) := by
  choose K hK using exists_lipschitzOnWith_coordinate hadd hedge
  choose F hF heq using fun x y => (hK x y).extend_real
  let C : ℝ → Cocycle := fun t x y => F x y t
  have hEq (t : ℝ) (ht : t ∈ s) : C t = B t := by
    funext x y
    exact (heq x y ht).symm
  refine ⟨C, fun x y => ⟨K x y, hF x y⟩, hEq, ?_, ?_⟩
  · intro t ht
    constructor
    · intro x y z
      have heq' : EqOn (fun r => C r x z) (fun r => C r x y + C r y z) s := by
        intro r hr
        change C r x z = C r x y + C r y z
        rw [hEq r hr]
        exact hadd r hr x y z
      exact heq'.closure (hF x z).continuous ((hF x y).continuous.add (hF y z).continuous) ht
    · intro x y
      apply le_on_closure (s := s) (x := t) _
        (hF x y).continuous.abs.continuousOn continuous_const.continuousOn ht
      intro r hr
      rw [← heq x y hr]
      exact hdom r hr x y
  · intro e
    apply LipschitzOnWith.closure ((hF e.1 (edgeHead e)).continuous.continuousOn)
    apply LipschitzOnWith.of_dist_le_mul
    intro u hu v hv
    change dist (F e.1 (edgeHead e) u) (F e.1 (edgeHead e) v) ≤
      (edgeCoeff e)⁻¹ * dist u v
    rw [← heq e.1 (edgeHead e) hu, ← heq e.1 (edgeHead e) hv]
    simpa only [Real.dist_eq, edgeValue] using hedge e u v hu hv

end AhlbergHoffman.A2.PartB.CornerFlux
