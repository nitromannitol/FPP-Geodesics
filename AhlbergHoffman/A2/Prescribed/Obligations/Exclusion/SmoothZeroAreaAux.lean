/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.PlaneNorm
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.ToPlane
public import AhlbergHoffman.Statements.UnitDir
public import AhlbergHoffman.A2.Core.Dual
public import AhlbergHoffman.A2.Core.Strip
public import AhlbergHoffman.A2.Prescribed.Core.Terminal
public import AhlbergHoffman.A2.Prescribed.Obligations.Wall.TerminalLimitLinearAux
public import AhlbergHoffman.Infra.Shape.Theorem

/-!
# Helpers for the zero face area of the collections of a smooth compact set

Deterministic helpers of `ae_faceSup_eq_zero_of_smooth` (Part III, Section 4.2).

* `smoothZeroAux_supportSet_neg`: the supporting forms at `-p` are the negatives of those at `p`;
* `smoothZeroAux_terminalFilter_mono`: enlarging the compact set enlarges the terminal filter;
* `smoothZeroAux_tendsto_of_cofinal`: if the normalized values of a field along sites `y_n / R_n → v`
  are eventually within `ε` of `ρ v`, then the field is spatially linear to `ρ`;
* `smoothZeroAux_exists_axis`: a nonzero linear form vanishes on `a + β Rot a` for a signed coordinate
  unit vector `a` and some `|β| ≤ 1`.
-/

public section

open Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- A form is supporting iff its negative is. -/
theorem smoothZeroAux_isSupporting_neg {μ : PlaneNorm} {ρ : Plane →L[ℝ] ℝ} (h : IsSupporting μ ρ) :
    IsSupporting μ (-ρ) := by
  obtain ⟨p, hp1, hp2, hp3⟩ := h
  refine ⟨-p, by rw [map_neg_eq_map]; exact hp1, by simp [hp2], fun q hq => ?_⟩
  have := hp3 (-q) (by rw [map_neg_eq_map]; exact hq)
  simpa using this

/-- The supporting forms at `-p` are the negatives of the supporting forms at `p`. -/
theorem smoothZeroAux_mem_supportSet_neg {μ : PlaneNorm} {p : Plane} {ρ : Plane →L[ℝ] ℝ} :
    ρ ∈ supportSet μ (-p) ↔ -ρ ∈ supportSet μ p := by
  rw [mem_supportSet, mem_supportSet]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨smoothZeroAux_isSupporting_neg h1, ?_⟩
    simpa using h2
  · rintro ⟨h1, h2⟩
    refine ⟨?_, by simpa using h2⟩
    simpa using smoothZeroAux_isSupporting_neg h1

/-- If `I_p = {r}` then `I_{-p} = {-r}`. -/
theorem smoothZeroAux_supportSet_neg {μ : PlaneNorm} {p : Plane} {r : Plane →L[ℝ] ℝ}
    (h : supportSet μ p = {r}) : supportSet μ (-p) = {-r} := by
  ext ρ
  rw [smoothZeroAux_mem_supportSet_neg, h, Set.mem_singleton_iff, Set.mem_singleton_iff,
    neg_eq_iff_eq_neg]

/-- The supporting forms at the direction `-u` normalized by the norm: the negatives of those at `u`. -/
theorem smoothZeroAux_supportSet_neg_dir {μ : PlaneNorm} {u : Plane} {r : Plane →L[ℝ] ℝ}
    (h : supportSet μ ((μ.1 u)⁻¹ • u) = {r}) :
    supportSet μ ((μ.1 (-u))⁻¹ • (-u)) = {-r} := by
  rw [map_neg_eq_map, smul_neg]
  exact smoothZeroAux_supportSet_neg h

/-- A supporting form takes the value `1` somewhere, hence is not zero. -/
theorem smoothZeroAux_ne_zero {μ : PlaneNorm} {p : Plane} {r : Plane →L[ℝ] ℝ}
    (h : r ∈ supportSet μ p) : r ≠ 0 := by
  rintro rfl
  have := h.2
  simp at this

/-- Enlarging a nonempty set `U` of directions enlarges the terminal filter. -/
theorem smoothZeroAux_terminalFilter_mono {U V : Set Plane} (hUV : U ⊆ V) (hU : U.Nonempty) :
    terminalFilter U ≤ terminalFilter V := by
  refine iInf_mono fun j => Filter.principal_mono.2 ?_
  rintro z ⟨h1, h2⟩
  exact ⟨h1, lt_of_le_of_lt (Metric.infDist_le_infDist_of_subset hUV hU) h2⟩

/-- **Spatial linearity from cofinal bounds.** If along every sequence of sites `y_n` with `|y_n| = R_n → ∞`
(more generally `R_n → ∞`) and `y_n / R_n → v` the values `f (y_n) / R_n` are eventually within every `ε` of
`ρ v`, then `|f y - ρ y| = o (|y|)`. -/
theorem smoothZeroAux_tendsto_of_cofinal (f : ℤ × ℤ → ℝ) (ρ : Plane →L[ℝ] ℝ)
    (hc : ∀ (v : Plane) (R : ℕ → ℝ) (y : ℕ → ℤ × ℤ), Tendsto R atTop atTop →
      Tendsto (fun n => (R n)⁻¹ • toPlane (y n)) atTop (𝓝 v) → ∀ ε : ℝ, 0 < ε →
        ∀ᶠ n in atTop, |f (y n) / R n - ρ v| ≤ ε) :
    Tendsto (fun y : ℤ × ℤ => |f y - ρ (toPlane y)| / ‖toPlane y‖) cofinite (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  by_contra hcon
  rw [eventually_cofinite] at hcon
  have hS : {y : ℤ × ℤ | ¬ dist (|f y - ρ (toPlane y)| / ‖toPlane y‖) 0 < ε}.Infinite := hcon
  -- an injective sequence of bad sites
  let e := hS.natEmbedding _
  set y : ℕ → ℤ × ℤ := fun j => (e j).1 with hy
  have hyinj : Function.Injective y := Subtype.val_injective.comp e.injective
  have hyS : ∀ j, ε ≤ |f (y j) - ρ (toPlane (y j))| / ‖toPlane (y j)‖ := by
    intro j
    have := (e j).2
    simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero, abs_div, abs_abs, abs_norm, not_lt] at this
    exact this
  have hynz : ∀ j, ‖toPlane (y j)‖ ≠ 0 := by
    intro j h0
    have := hyS j
    rw [h0, div_zero] at this
    exact absurd this (not_le.2 hε)
  have hRpos : ∀ j, 0 < ‖toPlane (y j)‖ := fun j => lt_of_le_of_ne (norm_nonneg _) (hynz j).symm
  -- compactness of the unit sphere
  obtain ⟨v, -, φ, hφ, hlim⟩ := (isCompact_sphere (0 : Plane) 1).tendsto_subseq
    (x := fun j => unitDir (y j))
    (fun j => by rw [mem_sphere_zero_iff_norm]; exact terminalAux_norm_unitDir (hynz j))
  set y' : ℕ → ℤ × ℤ := fun j => y (φ j) with hy'
  set R : ℕ → ℝ := fun j => ‖toPlane (y' j)‖ with hRdef
  have hR : Tendsto R atTop atTop := by
    have h1 : Tendsto y' atTop cofinite := by
      rw [← Nat.cofinite_eq_atTop]
      exact (hyinj.comp hφ.injective).tendsto_cofinite
    exact Shape.tendsto_norm_toPlane_cofinite.comp h1
  have hR0 : ∀ j, 0 < R j := fun j => hRpos (φ j)
  have hv : Tendsto (fun j => (R j)⁻¹ • toPlane (y' j)) atTop (𝓝 v) := hlim
  have hmain := hc v R y' hR hv (ε / 2) (by positivity)
  have hrv : Tendsto (fun j => ρ (unitDir (y' j))) atTop (𝓝 (ρ v)) :=
    (ρ.continuous.tendsto v).comp hlim
  have h3 := (Metric.tendsto_nhds.1 hrv) (ε / 2) (by positivity)
  obtain ⟨j, hj1, hj2⟩ := (hmain.and h3).exists
  have hsm : toPlane (y' j) = R j • unitDir (y' j) := by
    rw [hRdef, unitDir]
    simp only
    rw [smul_inv_smul₀ (hynz (φ j))]
  have hbad := hyS (φ j)
  rw [le_div_iff₀ (hR0 j)] at hbad
  have hρ : ρ (toPlane (y' j)) = R j * ρ (unitDir (y' j)) := by
    rw [hsm, map_smul, smul_eq_mul]
  have hfe : f (y' j) - ρ (toPlane (y' j)) = R j * (f (y' j) / R j - ρ (unitDir (y' j))) := by
    rw [hρ]
    field_simp [(hR0 j).ne']
  rw [hfe, abs_mul, abs_of_pos (hR0 j)] at hbad
  have hlt : |f (y' j) / R j - ρ (unitDir (y' j))| < ε := by
    have := abs_sub_le (f (y' j) / R j) (ρ v) (ρ (unitDir (y' j)))
    rw [Real.dist_eq] at hj2
    rw [abs_sub_comm] at hj2
    linarith
  have := mul_lt_mul_of_pos_left hlt (hR0 j)
  nlinarith [hR0 j]

/-- The coordinate decomposition of a vector of the plane. -/
theorem smoothZeroAux_decomp (x : Plane) :
    x = x 0 • toPlane (1, 0) + x 1 • toPlane (0, 1) := by
  ext i
  fin_cases i <;> simp [toPlane]

/-- A nonzero linear form vanishes on `a + β Rot a` for a signed coordinate unit vector `a` and some
`|β| ≤ 1`. -/
theorem smoothZeroAux_exists_axis (r : Plane →L[ℝ] ℝ) (hr : r ≠ 0) :
    ∃ a : ℤ × ℤ, (a = (1, 0) ∨ a = (-1, 0) ∨ a = (0, 1) ∨ a = (0, -1)) ∧ ∃ β : ℝ, |β| ≤ 1 ∧
      r (toPlane a + β • toPlane (rotZ a)) = 0 := by
  set a1 : ℝ := r (toPlane (1, 0)) with ha1
  set a2 : ℝ := r (toPlane (0, 1)) with ha2
  have hn : toPlane ((-1 : ℤ), (0 : ℤ)) = -toPlane (1, 0) := by
    ext i
    fin_cases i <;> simp [toPlane]
  have hkey : a1 ≠ 0 ∨ a2 ≠ 0 := by
    by_contra h
    push Not at h
    apply hr
    ext x
    have hx : r x = r (x 0 • toPlane (1, 0) + x 1 • toPlane (0, 1)) := by
      rw [← smoothZeroAux_decomp x]
    rw [hx, map_add, map_smul, map_smul]
    change x 0 • a1 + x 1 • a2 = 0
    rw [h.1, h.2]
    simp
  by_cases hle : |a1| ≤ |a2|
  · have ha2ne : a2 ≠ 0 := by
      intro h0
      rw [h0, abs_zero] at hle
      rcases hkey with h | h
      · exact h (abs_nonpos_iff.1 hle)
      · exact h h0
    refine ⟨(1, 0), Or.inl rfl, -a1 / a2, ?_, ?_⟩
    · rw [abs_div, abs_neg, div_le_one (abs_pos.2 ha2ne)]
      exact hle
    · have : rotZ ((1 : ℤ), (0 : ℤ)) = (0, 1) := by simp [rotZ]
      rw [this, map_add, map_smul, smul_eq_mul]
      change a1 + -a1 / a2 * a2 = 0
      field_simp
      ring
  · push Not at hle
    have ha1ne : a1 ≠ 0 := by
      intro h0
      rw [h0, abs_zero] at hle
      exact absurd hle (not_lt.2 (abs_nonneg _))
    refine ⟨(0, 1), Or.inr (Or.inr (Or.inl rfl)), a2 / a1, ?_, ?_⟩
    · rw [abs_div, div_le_one (abs_pos.2 ha1ne)]
      exact hle.le
    · have : rotZ ((0 : ℤ), (1 : ℤ)) = (-1, 0) := by simp [rotZ]
      rw [this, hn, map_add, map_smul, smul_eq_mul, map_neg]
      change a2 + a2 / a1 * -a1 = 0
      field_simp
      ring

end AhlbergHoffman.A2.Prescribed
