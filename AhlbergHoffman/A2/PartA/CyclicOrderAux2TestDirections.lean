/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.CyclicOrderAux2TestRays
public import AhlbergHoffman.R418.Geometry.Slope

/-!
# Forward directions outside a closed set and order of singleton-directed rays
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace AhlbergHoffman.A2.PartA

open R418

theorem exists_unit_fst_pos_outside_closed_set {K : Set Plane} (hK : IsClosed K)
    (hvertical : ¬(Convex.e1 ∈ K ∧ -Convex.e1 ∈ K)) {p : Plane} (hp : 0 < p 0) :
    ∃ q : Plane, ‖q‖ = 1 ∧ 0 < q 0 ∧ q ≠ p ∧ q ∉ K := by
  have hside : ∀ v : Plane, ‖v‖ = 1 → v 0 = 0 → v ∉ K →
      ∃ q : Plane, ‖q‖ = 1 ∧ 0 < q 0 ∧ q ≠ p ∧ q ∉ K := by
    intro v hvn hv0 hvK
    have hvp : v ≠ p := by intro he; apply hp.ne'; rw [← he, hv0]
    have hn : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).inv_tendsto_atTop
    let z : ℕ → Plane := fun n => v + (n : ℝ)⁻¹ • Convex.e0
    have hz : Tendsto z atTop (𝓝 v) := by
      simpa only [zero_smul, add_zero] using tendsto_const_nhds.add (hn.smul_const Convex.e0)
    have hnormv : ‖v‖ ≠ 0 := hvn ▸ one_ne_zero
    have hcont : ContinuousAt (fun x : Plane => ‖x‖⁻¹ • x) v :=
      (continuous_norm.continuousAt.inv₀ hnormv).smul continuousAt_id
    have hq : Tendsto (fun n => ‖z n‖⁻¹ • z n) atTop (𝓝 v) := by
      simpa only [Function.comp_def, hvn, inv_one, one_smul] using hcont.tendsto.comp hz
    have hP : {x : Plane | x ≠ p} ∈ 𝓝 v :=
      (isOpen_ne : IsOpen {x : Plane | x ≠ p}).mem_nhds hvp
    have havoid : ∀ᶠ n in atTop, ‖z n‖⁻¹ • z n ∉ K ∧ ‖z n‖⁻¹ • z n ≠ p :=
      hq.eventually (inter_mem (hK.isOpen_compl.mem_nhds hvK) hP)
    obtain ⟨n, hn0, hnK, hnp⟩ := ((eventually_gt_atTop 0).and havoid).exists
    have hz0 : 0 < z n 0 := by
      have he0 : Convex.e0 (0 : Fin 2) = 1 := by simp [Convex.e0]
      simp only [z, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hv0, he0, mul_one, zero_add]
      exact inv_pos.mpr (Nat.cast_pos.mpr hn0)
    have hzn : 0 < ‖z n‖ := norm_pos_iff.mpr (by
      intro he
      exact hz0.ne' (congrArg (fun x : Plane => x 0) he))
    refine ⟨‖z n‖⁻¹ • z n, ?_, ?_, hnp, hnK⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hzn.ne']
    · change 0 < ‖z n‖⁻¹ * z n 0
      exact mul_pos (inv_pos.mpr hzn) hz0
  by_cases hv : Convex.e1 ∈ K
  · exact hside (-Convex.e1) (by simp) (by simp) (fun h => hvertical ⟨hv, h⟩)
  · exact hside Convex.e1 (by simp) (by simp) hv

theorem eventuallyBelow_of_singleton_dirs {a b : ℕ → ℤ × ℤ}
    (ha : Planar.IsRay Planar.squareLattice a) (hb : Planar.IsRay Planar.squareLattice b)
    {p q : Plane} (hda : dir a = {p}) (hdb : dir b = {q})
    (hp : 0 < p 0) (hq : 0 < q 0)
    (hlt : Frame.std.slope p < Frame.std.slope q) : Planar.EventuallyBelow a b := by
  have hda' := Deductions.isDirectedIn_of_dir_subset ha.tendsto_cofinite hda.subset
  have hdb' := Deductions.isDirectedIn_of_dir_subset hb.tendsto_cofinite hdb.subset
  let δ := (Frame.std.slope q - Frame.std.slope p) / 3
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have hpa : ∀ u ∈ ({p} : Set Plane), 0 < inner ℝ Frame.std.e₁ u ∧
      Frame.std.slope p - δ < Frame.std.slope u ∧ Frame.std.slope u < Frame.std.slope p + δ := by
    intro u hu
    obtain rfl := mem_singleton_iff.mp hu
    refine ⟨?_, by linarith, by linarith⟩
    simpa [Frame.std, Convex.inner_eq] using hp
  have hqb : ∀ u ∈ ({q} : Set Plane), 0 < inner ℝ Frame.std.e₁ u ∧
      Frame.std.slope q - δ < Frame.std.slope u ∧ Frame.std.slope u < Frame.std.slope q + δ := by
    intro u hu
    obtain rfl := mem_singleton_iff.mp hu
    refine ⟨?_, by linarith, by linarith⟩
    simpa [Frame.std, Convex.inner_eq] using hq
  exact eventuallyBelow_of_slopeCone ha hb (by dsimp only [δ]; linarith)
    (Frame.eventually_mem_slopeCone Frame.std hpa hda')
    (Frame.eventually_mem_slopeCone Frame.std hqb hdb')

end AhlbergHoffman.A2.PartA
