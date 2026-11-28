/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.EndBoundary.Obligations.Row.TransverseEscapeAux
public import AhlbergHoffman.Infra.Shape.Radial
public import AhlbergHoffman.R418.Basic.Plane
public import AhlbergHoffman.R418.Rayb.Busemann
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.Statements.PlaneNorm

/-!
# The arm lemma for `tendsto_excess_atTop_of_transverse`

Part IV, Section 6. Suppose the passage time from a lattice point `y_n`
to a fixed root `w` equals the value `B(y_n, w)` of the Busemann function of an arm asymptotically linear to
a form `r` whose contact arc is `{u}`, along the points `y_n = q₀ + (ε φ(n)) τ` of a lattice row. Then `τ` is
parallel to `u`:

* `transverseEscape_arm`: rooted shape at `w` gives `T(w, y_n) = μ(y_n - w) + o(|y_n - w|)`, the
  asymptote of the Busemann function moved to the root `w` gives `T(y_n, w) = C - r(y_n) + o(|y_n|)`,
  so `μ(h) + r(h) = 0` for the limit direction `h` of `(y_n - w) / |y_n - w|`; then `-h` lies in the contact arc.
-/

public section

open Filter Set Topology Asymptotics

namespace AhlbergHoffman.A2.EndBoundary

/-- **The arm lemma.** If the passage time to the root `w` equals the Busemann function `B(·, w)` of an arm
asymptotically linear to `r` along the row points `q₀ + (ε φ(n)) τ`, and the contact arc of `r` is `{u}`,
then `τ` is a real multiple of `u`. -/
theorem transverseEscape_arm (μ : PlaneNorm) (ω : Config)
    (hsh : ∀ x : ℤ × ℤ, Tendsto (fun z : ℤ × ℤ =>
      |(passageTime ω x (x + z) : ℝ) - μ.1 (toPlane z)| / ‖toPlane z‖) cofinite (𝓝 0))
    (g : ℕ → ℤ × ℤ) (r : Plane →L[ℝ] ℝ) (u : Plane) (hr : contactArc μ r = {u})
    (hl : BusemannLinearTo ω g r) (B : ℤ × ℤ → ℤ × ℤ → ℝ) (hB : IsBusemann ω g B)
    (w q0 τ : ℤ × ℤ) (hτ0 : toPlane τ ≠ 0) (ε : ℤ) (hε : ε = 1 ∨ ε = -1) (φ : ℕ → ℕ)
    (hφ : StrictMono φ)
    (hhit : ∀ n : ℕ, (passageTime ω (q0 + (ε * (φ n : ℤ)) • τ) w : ℝ) =
      B (q0 + (ε * (φ n : ℤ)) • τ) w) :
    ∃ c : ℝ, toPlane τ = c • u := by
  obtain ⟨B₀, hB₀, hlin⟩ := hl
  have hBB : B₀ = B := R418.isBusemann_unique hB₀ hB
  subst hBB
  set z : ℕ → ℤ × ℤ := fun n => q0 + (ε * (φ n : ℤ)) • τ with hz
  have hτ : τ ≠ 0 := fun h => hτ0 (by rw [h]; exact AhlbergHoffman.Shape.toPlane_zero)
  have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have hzinj : Function.Injective z := by
    intro n n' hnn
    have h1 : (ε * (φ n : ℤ)) • τ = (ε * (φ n' : ℤ)) • τ := add_left_cancel hnn
    have h2 := smul_left_injective ℤ hτ h1
    have h3 : (φ n : ℤ) = φ n' := mul_left_cancel₀ hε0 h2
    exact hφ.injective (by exact_mod_cast h3)
  have hzc : Tendsto z atTop cofinite := by
    rw [← Nat.cofinite_eq_atTop]
    exact hzinj.tendsto_cofinite
  have hzwinj : Function.Injective (fun n => z n - w) := fun n n' h => hzinj (sub_left_inj.1 h)
  have hzwc : Tendsto (fun n => z n - w) atTop cofinite := by
    rw [← Nat.cofinite_eq_atTop]
    exact hzwinj.tendsto_cofinite
  -- the row in the plane
  set t : Plane := toPlane τ with ht
  set t' : Plane := (ε : ℝ) • t with ht'
  set a : Plane := toPlane q0 - toPlane w with ha
  set m : ℕ → ℝ := fun n => (φ n : ℝ) with hm
  have hm' : Tendsto m atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop
  have hε' : (ε : ℝ) * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hε0' : (ε : ℝ) ≠ 0 := by exact_mod_cast hε0
  have ht'0 : t' ≠ 0 := smul_ne_zero hε0' hτ0
  have hd : ∀ n, toPlane (z n - w) = a + m n • t' := by
    intro n
    simp only [hz, ha, hm, ht', ht, R418.toPlane_sub, R418.toPlane_add, R418.toPlane_zsmul,
      smul_smul]
    push_cast
    rw [mul_comm (φ n : ℝ)]
    abel
  obtain ⟨hnorm, hdir⟩ := transverseEscape_tendsto_unit a t' ht'0 m hm'
  -- the two asymptotic estimates
  have h1 : (fun n => (passageTime ω w (z n) : ℝ) - μ.1 (toPlane (z n - w))) =o[atTop]
      (fun n => ‖toPlane (z n - w)‖) := by
    have := transverseEscape_isLittleO_seq
      (F := fun y : ℤ × ℤ => (passageTime ω w (w + y) : ℝ) - μ.1 (toPlane y)) (hsh w) hzwc
    simpa using this
  have h2 : (fun n => (passageTime ω w (z n) : ℝ) - (B₀ 0 w - r (toPlane (z n)))) =o[atTop]
      (fun n => ‖toPlane (z n)‖) := by
    have := (transverseEscape_isLittleO_seq
      (F := fun y : ℤ × ℤ => B₀ 0 y - r (toPlane y)) hlin hzc).neg_left
    refine this.congr_left fun n => ?_
    rw [AhlbergHoffman.Shape.passageTime_symm, hhit n, R418.isBusemann_add hB₀ 0 (z n) w]
    ring
  have hcore := transverseEscape_core_analytic μ.1 (Convex.continuous_seminorm μ.1) r
    (fun n => toPlane (z n)) (toPlane w) (fun n => (passageTime ω w (z n) : ℝ)) (B₀ 0 w)
    (by simpa only [← R418.toPlane_sub, hd] using hnorm) (‖t'‖⁻¹ • t')
    (by simpa only [← R418.toPlane_sub, hd] using hdir)
    (by simpa only [← R418.toPlane_sub] using h1) h2
  -- the unit vector `h = t' / ‖t'‖` has `-h` in the contact arc
  have hnt' : 0 < ‖t'‖ := norm_pos_iff.2 ht'0
  have hh1 : ‖‖t'‖⁻¹ • t'‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnt'.ne']
  have hmem : -(‖t'‖⁻¹ • t') ∈ contactArc μ r := by
    refine ⟨by rw [norm_neg, hh1], ?_⟩
    rw [map_neg_eq_map, map_neg]
    linarith
  rw [hr, Set.mem_singleton_iff] at hmem
  refine ⟨ε * (-‖t'‖), ?_⟩
  have hu : ‖t'‖⁻¹ • t' = -u := by rw [← hmem, neg_neg]
  have ht'u : t' = (-‖t'‖) • u := by
    have h3 : t' = ‖t'‖ • (‖t'‖⁻¹ • t') := by
      rw [smul_smul, mul_inv_cancel₀ hnt'.ne', one_smul]
    calc t' = ‖t'‖ • (‖t'‖⁻¹ • t') := h3
      _ = ‖t'‖ • (-u) := by rw [hu]
      _ = (-‖t'‖) • u := by rw [smul_neg, neg_smul]
  calc toPlane τ = (ε : ℝ) • ((ε : ℝ) • t) := by rw [smul_smul, hε', one_smul]
    _ = (ε : ℝ) • ((-‖t'‖) • u) := by rw [← ht', ← ht'u]
    _ = (ε * (-‖t'‖)) • u := by rw [smul_smul]

end AhlbergHoffman.A2.EndBoundary
