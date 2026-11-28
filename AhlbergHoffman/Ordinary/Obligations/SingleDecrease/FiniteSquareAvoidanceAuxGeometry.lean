/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Ordinary.Core.Terminal
public import AhlbergHoffman.Infra.RayGlue
public import AhlbergHoffman.Infra.Convex.Basic
public import AhlbergHoffman.Ordinary.Obligations.SingleDecrease.EventuallyToContactIff

/-!
# Helpers for finite-square avoidance

Source: Part I, Section 9 (first step of (9.3a): every fixed finite square is
eventually missed by every Geo(b, z), z → S_f).

* `isGeodesic_dropUntil`: the part of a geodesic walk after a visited site is a geodesic walk.
* `isCompact_contactArc`, `contactArc_nonempty`: the contact arc of a supporting form is a nonempty compact set.
* `exists_seq_of_not_eventually`: if a property fails frequently for `(b, z) → (∞, K)` then it fails along a sequence
  `b_j → ∞`, `z_j → K`.
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary.FiniteSquareAvoidanceAux

/-- **The tail of a geodesic is a geodesic.** If a geodesic walk visits `w`, the part of it after the first visit to `w`
attains the passage time from `w` to its endpoint. -/
theorem isGeodesic_dropUntil {ω : Config} {u v : ℤ × ℤ} {p : grid.Walk u v} (hp : IsGeodesic ω p) {w : ℤ × ℤ}
    (hw : w ∈ p.support) : IsGeodesic ω (p.dropUntil w hw) := by
  have hsplit : walkCost ω p = walkCost ω (p.takeUntil w hw) + walkCost ω (p.dropUntil w hw) := by
    conv_lhs => rw [← SimpleGraph.Walk.take_spec p hw]
    rw [Glue.walkCost_append]
  have h1 : passageTime ω u w ≤ walkCost ω (p.takeUntil w hw) := Glue.passageTime_le ω _
  have h2 : passageTime ω w v ≤ walkCost ω (p.dropUntil w hw) := Glue.passageTime_le ω _
  have h3 := Shape.passageTime_triangle ω u w v
  have hp' : walkCost ω p = passageTime ω u v := hp
  refine le_antisymm ?_ h2
  rw [← NNReal.coe_le_coe]
  have := (NNReal.coe_le_coe.2 h3)
  have := (NNReal.coe_le_coe.2 h1)
  have hs : (walkCost ω p : ℝ) = walkCost ω (p.takeUntil w hw) + walkCost ω (p.dropUntil w hw) := by
    exact_mod_cast hsplit
  have hp'' : (walkCost ω p : ℝ) = passageTime ω u v := by exact_mod_cast hp'
  push_cast at *
  linarith

/-- The contact arc of any form is compact. -/
theorem isCompact_contactArc (μ : PlaneNorm) (f : Plane →L[ℝ] ℝ) : IsCompact (contactArc μ f) := by
  refine (isCompact_sphere (0 : Plane) 1).of_isClosed_subset ?_ fun x hx => by simpa using hx.1
  exact (isClosed_eq continuous_norm continuous_const).inter
    (isClosed_eq (Convex.continuous_seminorm μ.1) f.continuous)

/-- The contact arc of a supporting form is nonempty. -/
theorem contactArc_nonempty {μ : PlaneNorm} {f : Plane →L[ℝ] ℝ} (hf : IsSupporting μ f) :
    (contactArc μ f).Nonempty := by
  obtain ⟨p, hp1, hfp, -⟩ := hf
  have hp0 : p ≠ 0 := by
    rintro rfl
    simp at hp1
  have hn : 0 < ‖p‖ := norm_pos_iff.2 hp0
  refine ⟨‖p‖⁻¹ • p, ?_, ?_⟩
  · simp [norm_smul, hn.ne']
  · rw [map_smul_eq_mul, map_smul, smul_eq_mul, hp1, hfp, Real.norm_eq_abs, abs_inv, abs_of_pos hn]

/-- The filter `cofinite` of lattice sites is countably generated. -/
theorem isCountablyGenerated_cofinite : (cofinite : Filter (ℤ × ℤ)).IsCountablyGenerated :=
  HasCountableBasis.isCountablyGenerated ⟨hasBasis_cofinite, Set.Countable.ofPred_finite⟩

/-- For a nonempty compact `K`, the filter of terminals `z → K` is countably generated. -/
theorem isCountablyGenerated_toContact {K : Set Plane} (hK : IsCompact K) (hne : K.Nonempty) :
    (toContact K).IsCountablyGenerated := by
  refine Filter.HasBasis.isCountablyGenerated (ι := ℕ) (p := fun _ => True)
    (s := fun j : ℕ => {z : ℤ × ℤ | (j : ℝ) ≤ ‖toPlane z‖ ∧ Metric.infDist (unitDir z) K < 1 / ((j : ℝ) + 1)}) ?_
  rw [Filter.hasBasis_iff]
  intro t
  refine (eventually_toContact_iff hK hne (· ∈ t)).trans ?_
  simp only [true_and]
  refine exists_congr fun j => ?_
  exact ⟨fun h z hz => h z hz.1 hz.2, fun h z h1 h2 => h ⟨h1, h2⟩⟩

/-- **A failing property gives a failing sequence.** If a property of pairs `(b, z)` does not hold eventually for
`(b, z) → (∞, K)`, then there are sequences `b_j → ∞` and `z_j → K` along which it fails at every index. -/
theorem exists_seq_of_not_eventually {K : Set Plane} (hK : IsCompact K) (hne : K.Nonempty)
    {Q : ℤ × ℤ → ℤ × ℤ → Prop} (h : ¬ ∀ᶠ bz in cofinite ×ˢ toContact K, Q bz.1 bz.2) :
    ∃ b z : ℕ → ℤ × ℤ, Tendsto b atTop cofinite ∧ Tendsto z atTop (toContact K) ∧ ∀ j, ¬ Q (b j) (z j) := by
  have := isCountablyGenerated_cofinite
  have := isCountablyGenerated_toContact hK hne
  have hfreq : ∃ᶠ bz in cofinite ×ˢ toContact K, ¬ Q bz.1 bz.2 := Filter.not_eventually.1 h
  obtain ⟨x, hx, hxQ⟩ := exists_seq_forall_of_frequently hfreq
  rw [Filter.tendsto_prod_iff'] at hx
  exact ⟨fun j => (x j).1, fun j => (x j).2, hx.1, hx.2, hxQ⟩

end AhlbergHoffman.Ordinary.FiniteSquareAvoidanceAux
