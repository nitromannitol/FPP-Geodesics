/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Ordinary.Obligations.Contact.ContactOrder
public import AhlbergHoffman.Infra.Convex.Circle
public import AhlbergHoffman.Infra.Convex.Smooth
public import Mathlib.Topology.Order.IntermediateValue

public section

open Set Topology

namespace AhlbergHoffman.Ordinary.SupportingFamilyAux

theorem form_apply (g : Plane →L[ℝ] ℝ) (x : Plane) :
    g x = x 0 * g (!₂[1, 0]) + x 1 * g (!₂[0, 1]) := by
  have hx : x = x 0 • (!₂[1, 0] : Plane) + x 1 • (!₂[0, 1] : Plane) := by
    ext i
    fin_cases i <;> simp
  conv_lhs => rw [hx]
  simp only [map_add, map_smul, smul_eq_mul]

theorem grad_coord (g : Plane →L[ℝ] ℝ) (i : Fin 2) :
    Convex.grad g i = g (EuclideanSpace.single i 1) := by
  rw [← Convex.inner_grad]
  simp [PiLp.inner_apply]

theorem supporting_eq_of_first_eq (μ : PlaneNorm)
    (hswap : ∀ x : Plane, μ.1 (!₂[x 1, x 0]) = μ.1 x)
    (hrefl : ∀ x : Plane, μ.1 (!₂[-x 0, x 1]) = μ.1 x)
    (hdiff : ∀ x : Plane, x ≠ 0 → DifferentiableAt ℝ μ.1 x)
    (f g : Plane →L[ℝ] ℝ) (hf : IsSupporting μ f) (hg : IsSupporting μ g)
    (hf2 : 0 < f (!₂[0, 1])) (hg2 : 0 < g (!₂[0, 1]))
    (hfg : f (!₂[1, 0]) = g (!₂[1, 0])) : f = g := by
  have hle : ∀ (p q : Plane →L[ℝ] ℝ), IsSupporting μ p → IsSupporting μ q →
      0 < p (!₂[0, 1]) → 0 < q (!₂[0, 1]) →
      p (!₂[1, 0]) = q (!₂[1, 0]) → q (!₂[0, 1]) ≤ p (!₂[0, 1]) := by
    intro p q hp hq hp2 hq2 hpq
    obtain ⟨u, hu⟩ := Convex.IsSupporting.contactArc_nonempty (μ := μ.1) hp
    have hu2 := (contactArc_pos_and_lt_of_firstCoeff_lt μ hswap hrefl hdiff
      p q hp hq hp2 hq2).1 u hu
    have hqu := Convex.IsSupporting.le μ.2 (show Convex.IsSupporting μ.1 q from hq) u
    rw [hu.2, form_apply p u, form_apply q u, hpq] at hqu
    nlinarith only [hqu, hu2]
  have h2 := le_antisymm (hle g f hg hf hg2 hf2 hfg.symm)
    (hle f g hf hg hf2 hg2 hfg)
  ext x
  rw [form_apply f x, form_apply g x, hfg, h2]

/-- A path through a supporting form obtained by translating its normal horizontally. -/
theorem exists_supporting_path (μ : PlaneNorm) (f : Plane →L[ℝ] ℝ)
    (hf : IsSupporting μ f) (hf2 : 0 < f (!₂[0, 1])) :
    ∃ ψ : ℝ → Plane →L[ℝ] ℝ, Continuous ψ ∧ ψ 0 = f ∧ Function.Injective ψ ∧
      ∀ t, IsSupporting μ (ψ t) ∧ 0 < ψ t (!₂[0, 1]) := by
  classical
  let v : ℝ → Plane := fun t => Convex.grad f + t • Convex.e0
  have he0 : (Convex.e0 : Plane) = !₂[1, 0] := by ext i; fin_cases i <;> simp
  have he1 : (Convex.e1 : Plane) = !₂[0, 1] := by ext i; fin_cases i <;> simp
  have hg0 : Convex.grad f 0 = f (!₂[1, 0]) := by simpa [← he0] using grad_coord f 0
  have hg1 : Convex.grad f 1 = f (!₂[0, 1]) := by simpa [← he1] using grad_coord f 1
  have hv1 (t : ℝ) : v t 1 = f (!₂[0, 1]) := by simp [v, hg1]
  have hv0 (t : ℝ) : v t 0 = f (!₂[1, 0]) + t := by simp [v, hg0]
  have hvne (t : ℝ) : v t ≠ 0 := by
    intro h
    have := congrArg (fun x : Plane => x 1) h
    rw [hv1] at this
    simp only [PiLp.zero_apply] at this
    exact hf2.ne' this
  let n : ℝ → Metric.sphere (0 : Plane) 1 := fun t =>
    ⟨‖v t‖⁻¹ • v t, by simp [norm_smul, norm_ne_zero_iff.mpr (hvne t)]⟩
  have hv : Continuous v := continuous_const.add (continuous_id.smul continuous_const)
  have hn : Continuous n := by
    apply Continuous.subtype_mk
    exact (hv.norm.inv₀ (fun t => norm_ne_zero_iff.mpr (hvne t))).smul hv
  let H := Convex.supportingHomeomorph μ.2
  let ψ : ℝ → Plane →L[ℝ] ℝ := fun t => (H.symm (n t)).val
  have hψ : Continuous ψ := continuous_subtype_val.comp (H.symm.continuous.comp hn)
  have hnorm (t : ℝ) : ‖Convex.grad (ψ t)‖⁻¹ • Convex.grad (ψ t) = (n t).val := by
    rw [← Convex.supportingHomeomorph_apply μ.2 (H.symm (n t))]
    exact congrArg Subtype.val (H.apply_symm_apply (n t))
  have hpos (t : ℝ) : 0 < ψ t (!₂[0, 1]) := by
    have hh := congrArg (fun x : Plane => x 1) (hnorm t)
    change (‖Convex.grad (ψ t)‖⁻¹ • Convex.grad (ψ t)) 1 =
      (‖v t‖⁻¹ • v t) 1 at hh
    have hgc : Convex.grad (ψ t) 1 = ψ t (!₂[0, 1]) := by
      simpa [← he1] using grad_coord (ψ t) 1
    simp only [PiLp.smul_apply, smul_eq_mul, hgc, hv1] at hh
    have hr : 0 < ‖v t‖⁻¹ * f (!₂[0, 1]) := mul_pos (inv_pos.mpr (norm_pos_iff.mpr (hvne t))) hf2
    have hhpos : 0 < ‖Convex.grad (ψ t)‖⁻¹ * ψ t (!₂[0, 1]) := hh ▸ hr
    exact (mul_pos_iff.mp hhpos).resolve_right (fun h => (inv_nonneg.mpr (norm_nonneg _)).not_gt h.1) |>.2
  refine ⟨ψ, hψ, ?_, ?_, fun t => ⟨(H.symm (n t)).property, hpos t⟩⟩
  · have hn0 : n 0 = H ⟨f, hf⟩ := by
      apply Subtype.ext
      rw [Convex.supportingHomeomorph_apply]
      simp [n, v]
    change (H.symm (n 0)).val = f
    rw [hn0, H.symm_apply_apply]
  · intro s t hst
    have hnEq : (n s).val = (n t).val := (hnorm s).symm.trans ((congrArg (fun g : Plane →L[ℝ] ℝ => ‖Convex.grad g‖⁻¹ • Convex.grad g) hst).trans (hnorm t))
    have h1 := congrArg (fun x : Plane => x 1) hnEq
    have h0 := congrArg (fun x : Plane => x 0) hnEq
    change ‖v s‖⁻¹ * v s 1 = ‖v t‖⁻¹ * v t 1 at h1
    change ‖v s‖⁻¹ * v s 0 = ‖v t‖⁻¹ * v t 0 at h0
    rw [hv1, hv1] at h1
    have hinv := (mul_right_cancel₀ hf2.ne') h1
    rw [hinv, hv0, hv0] at h0
    exact add_left_cancel ((mul_left_cancel₀ (inv_ne_zero (norm_ne_zero_iff.mpr (hvne t)))) h0)

end AhlbergHoffman.Ordinary.SupportingFamilyAux
