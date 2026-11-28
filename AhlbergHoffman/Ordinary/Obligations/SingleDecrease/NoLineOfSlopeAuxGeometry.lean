/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Ordinary.Core.Terminal
public import AhlbergHoffman.R418.Geometry.Frame
public import AhlbergHoffman.Infra.Shape.Theorem

/-!
# Helpers for "no line of a prescribed slope": deterministic geometry

Source: Part I, Section 9 (the rightmost-site argument, in the form of finite
ancestry of the successor graph of the prescribed family).

* `tendsto_fst_of_tendsto_toContact`: a sequence tending to a compact contact set `K` lying in the open half-plane
  `{⟪e₁, ·⟫ > 0}` of a lattice frame has first frame coordinate tending to `+∞`;
* `busemannLinearTo_tail_iff`: a tail of a ray is Busemann-linear to `f` iff the ray is;
* `false_of_finite_anc`: a family of rays that is unique among the rays Busemann-linear to `f`, with finite ancestor
  sets, has no injective bigeodesic with a Busemann-linear forward arm.
-/

@[expose] public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary.NoLineOfSlopeAux

/-- A sequence tending to a compact contact set `K` in the open half-plane `{⟪e₁, ·⟫ > 0}` of a frame has first
frame coordinate tending to `+∞`. -/
theorem tendsto_fst_of_tendsto_toContact {K : Set Plane} (hK : IsCompact K) (hne : K.Nonempty)
    (F : R418.Frame) (hF : ∀ u ∈ K, 0 < inner ℝ F.e₁ u) {g : ℕ → ℤ × ℤ}
    (hg : Tendsto g atTop (toContact K)) :
    Tendsto (fun n => (F.R (g n)).1) atTop atTop := by
  obtain ⟨hcof, hdir⟩ := tendsto_inf.1 hg
  have hdir' : Tendsto (unitDir ∘ g) atTop (𝓝ˢ K) := tendsto_comap_iff.1 hdir
  let L : Plane →L[ℝ] ℝ := innerSL ℝ F.e₁
  have hL : ∀ v, L v = inner ℝ F.e₁ v := fun v => innerSL_apply_apply ℝ F.e₁ v
  obtain ⟨u, hu, hmin⟩ := hK.exists_isMinOn hne L.continuous.continuousOn
  have hc : 0 < L u / 2 := half_pos (by rw [hL]; exact hF u hu)
  have hU : {v : Plane | L u / 2 < L v} ∈ 𝓝ˢ K :=
    (isOpen_lt continuous_const L.continuous).mem_nhdsSet.mpr fun v hv =>
      lt_of_lt_of_le (half_lt_self (by rw [hL]; exact hF u hu)) (hmin hv)
  have hbound : ∀ᶠ k in atTop, L u / 2 * ‖toPlane (g k)‖ ≤ L (toPlane (g k)) := by
    filter_upwards [hdir' hU, hcof.eventually (Filter.eventually_cofinite_ne 0)] with k hk hkg
    have hng : toPlane (g k) ≠ 0 := by
      intro hz
      apply hkg
      have h₀ := congrArg (fun v : Plane => v 0) hz
      have h₁ := congrArg (fun v : Plane => v 1) hz
      simp [toPlane] at h₀ h₁
      exact Prod.ext h₀ h₁
    have hn : 0 < ‖toPlane (g k)‖ := norm_pos_iff.mpr hng
    change L u / 2 < L (unitDir (g k)) at hk
    rw [unitDir, map_smul, smul_eq_mul] at hk
    calc
      L u / 2 * ‖toPlane (g k)‖ ≤
          (‖toPlane (g k)‖⁻¹ * L (toPlane (g k))) * ‖toPlane (g k)‖ :=
        mul_le_mul_of_nonneg_right hk.le hn.le
      _ = L (toPlane (g k)) := by field_simp
  have hreal : Tendsto (fun k => (((F.R (g k)).1 : ℤ) : ℝ)) atTop atTop := by
    have h1 : Tendsto (fun k => L (toPlane (g k))) atTop atTop :=
      tendsto_atTop_mono' atTop hbound
        ((Shape.tendsto_norm_toPlane_cofinite.comp hcof).const_mul_atTop hc)
    refine h1.congr fun k => ?_
    rw [F.fst_eq, hL]
  exact tendsto_intCast_atTop_iff.1 hreal

/-- A tail of a ray is Busemann-linear to `f` iff the ray is. -/
theorem busemannLinearTo_tail_iff {ω : Config} {g : ℕ → ℤ × ℤ} {f : Plane →L[ℝ] ℝ} (c : ℕ) :
    BusemannLinearTo ω (fun n => g (n + c)) f ↔ BusemannLinearTo ω g f := by
  unfold BusemannLinearTo IsBusemann
  refine exists_congr fun B => and_congr_left fun _ => ?_
  refine forall_congr' fun x => forall_congr' fun y => ?_
  exact tendsto_add_atTop_iff_nat (f := fun k => (passageTime ω x (g k) : ℝ) - passageTime ω y (g k)) c

/-- **Finite ancestry excludes a line.** If `G` picks the unique ray from each root that is Busemann-linear to `f`,
every ancestor set `{z | ∃ n, G z n = v}` is finite, and bigeodesics are injective, then no bigeodesic has a
forward arm that is Busemann-linear to `f`: the sites `q (-m)` would all be ancestors of `q 0`. -/
theorem false_of_finite_anc {ω : Config} {f : Plane →L[ℝ] ℝ} {G : ℤ × ℤ → ℕ → ℤ × ℤ}
    (hunique : ∀ x, ∀ g ∈ rays ω x, BusemannLinearTo ω g f → g = G x)
    (hfin : ∀ v, {z | ∃ n, G z n = v}.Finite)
    (hinj : ∀ g : ℤ → ℤ × ℤ, IsBigeodesic ω g → Function.Injective g)
    {q : ℤ → ℤ × ℤ} (hq : IsBigeodesic ω q) (hB : BusemannLinearTo ω (fun j : ℕ => q j) f) : False := by
  have hm : ∀ m : ℕ, G (q (-(m : ℤ))) m = q 0 := by
    intro m
    have hray : (fun k : ℕ => q (-(m : ℤ) + k)) ∈ rays ω (q (-(m : ℤ))) :=
      ⟨by simp, hq (-(m : ℤ))⟩
    have hlin : BusemannLinearTo ω (fun k : ℕ => q (-(m : ℤ) + k)) f := by
      rw [← busemannLinearTo_tail_iff m]
      convert hB using 2 with n
      congr 1
      push_cast
      ring
    have := congrFun (hunique _ _ hray hlin) m
    rw [← this]
    simp
  have hinjm : Function.Injective fun m : ℕ => q (-(m : ℤ)) := fun a b hab => by
    have := hinj q hq hab
    omega
  exact Set.infinite_of_injective_forall_mem (s := {z | ∃ n, G z n = q 0}) hinjm
    (fun m => ⟨m, hm m⟩) (hfin (q 0))

end AhlbergHoffman.Ordinary.NoLineOfSlopeAux
