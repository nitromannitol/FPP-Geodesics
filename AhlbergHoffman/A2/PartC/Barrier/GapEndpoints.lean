/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.Barrier.SupportingCircle
public import AhlbergHoffman.A2.Core.Dual

/-! # Endpoints of a supporting arc that norms one corner -/

@[expose] public section

open Set Filter
open scoped Topology

namespace AhlbergHoffman.A2.PartC.Barrier

open InnerCone

noncomputable def supportArc (μ : PlaneNorm)
    (a b : {r : Plane →L[ℝ] ℝ | IsSupporting μ r}) (t : ℝ) :
    {r : Plane →L[ℝ] ℝ | IsSupporting μ r} :=
  let e := supportingCircle μ
  e.symm (Circle.exp (t * Circle.angleDiff (e a) (e b)) * e a)

theorem continuous_supportArc (μ : PlaneNorm)
    (a b : {r : Plane →L[ℝ] ℝ | IsSupporting μ r}) : Continuous (supportArc μ a b) := by
  exact (supportingCircle μ).symm.continuous.comp
    ((Circle.exp.continuous.comp (continuous_id.mul_const _)).mul continuous_const)

theorem supportArc_zero (μ : PlaneNorm)
    (a b : {r : Plane →L[ℝ] ℝ | IsSupporting μ r}) : supportArc μ a b 0 = a := by
  simp only [supportArc, zero_mul, Circle.exp_zero, one_mul, Homeomorph.symm_apply_apply]

theorem supportArc_one (μ : PlaneNorm)
    (a b : {r : Plane →L[ℝ] ℝ | IsSupporting μ r}) : supportArc μ a b 1 = b := by
  simp only [supportArc, one_mul, Circle.exp_angleDiff_mul, Homeomorph.symm_apply_apply]

theorem slopeCCW_supportArc (μ : PlaneNorm)
    (a b : {r : Plane →L[ℝ] ℝ | IsSupporting μ r}) (hab : a ≠ b)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : SlopeCCW a.1 (supportArc μ a b t).1 b.1 := by
  let e := supportingCircle μ
  let d := Circle.angleDiff (e a) (e b)
  have hd : 0 < d := Circle.angleDiff_pos (fun he => hab (e.injective he))
  have hd2 : d < 2 * Real.pi := Circle.angleDiff_lt_two_pi _ _
  have htd : 0 < t * d := mul_pos ht.1 hd
  have htd' : t * d < d := by simpa only [one_mul] using mul_lt_mul_of_pos_right ht.2 hd
  apply (supportingCircle_slopeCCW_iff μ a (supportArc μ a b t) b).mp
  change ArgCCW (e a) (e (e.symm (Circle.exp (t * d) * e a))) (e b)
  rw [e.apply_symm_apply]
  apply (argCCW_iff_angleDiff (p := e a) (s := Circle.exp (t * d) * e a) (q := e b)).mpr
  rw [angleDiff_exp_mul (e a) ⟨htd.le, htd'.trans hd2⟩]
  exact ⟨htd, htd'⟩

/-- If every supporting normal in the open arc from `a` to `b` norms `p`, both endpoints
norm `p` as well. This is the endpoint step needed when applying the description of gaps
to an adjacent gap. -/
theorem mem_supportSet_endpoints_of_arc {μ : PlaneNorm} {p : Plane}
    {a b : Plane →L[ℝ] ℝ} (ha : IsSupporting μ a) (hb : IsSupporting μ b) (hab : a ≠ b)
    (hJ : ∀ r : Plane →L[ℝ] ℝ, IsSupporting μ r → SlopeCCW a r b → r p = 1) :
    a ∈ supportSet μ p ∧ b ∈ supportSet μ p := by
  let aa : {r : Plane →L[ℝ] ℝ | IsSupporting μ r} := ⟨a, ha⟩
  let bb : {r : Plane →L[ℝ] ℝ | IsSupporting μ r} := ⟨b, hb⟩
  let S : Set ℝ := {t | (supportArc μ aa bb t).1 p = 1}
  have hS : IsClosed S := isClosed_eq
    ((continuous_subtype_val.comp (continuous_supportArc μ aa bb)).clm_apply continuous_const)
    continuous_const
  have hsub : Ioo (0 : ℝ) 1 ⊆ S := by
    intro t ht
    exact hJ _ (supportArc μ aa bb t).2
      (slopeCCW_supportArc μ aa bb (fun he => hab (congrArg Subtype.val he)) ht)
  have hc : closure (Ioo (0 : ℝ) 1) ⊆ S := closure_minimal hsub hS
  have hcl : closure (Ioo (0 : ℝ) 1) = Icc (0 : ℝ) 1 := closure_Ioo (by norm_num)
  have h0 := hc (hcl.symm ▸ (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num))
  have h1 := hc (hcl.symm ▸ (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num))
  change (supportArc μ aa bb 0).1 p = 1 at h0
  change (supportArc μ aa bb 1).1 p = 1 at h1
  rw [supportArc_zero] at h0
  rw [supportArc_one] at h1
  exact ⟨⟨ha, h0⟩, ⟨hb, h1⟩⟩

end AhlbergHoffman.A2.PartC.Barrier
