/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.AssumptionA1
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Ordinary.Core.Law
public import AhlbergHoffman.Ordinary.Main.Differentiability
public import AhlbergHoffman.Infra.Shape.Lattice
public import AhlbergHoffman.Infra.Shape.Cylinder
public import AhlbergHoffman.Infra.Convex.Basic
public import AhlbergHoffman.Infra.Convex.Smooth

/-!
# The expected width on a marked grid: grid sites, shifts and real-variable bookkeeping

Source: Part I, Section 8.

The sites `x₀ + (i k, 0)` of the marked grid, the iterates of the shift by `(k, 0)`, the transport of the order of
contact arcs, the derivative of the shape norm at a contact point, and the passage from "for every `ε`, eventually"
to a single sequence `ε_N → 0`.
-/

@[expose] public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.Ordinary.ExpectedWidthBoundAux

/-- The grid site `x₀ + (i k, 0)`. -/
def site (x₀ : ℤ × ℤ) (k i : ℕ) : ℤ × ℤ := x₀ + (((i : ℤ) * k), 0)

theorem site_zero (x₀ : ℤ × ℤ) (k : ℕ) : site x₀ k 0 = x₀ := by
  simp [site]

theorem site_one (x₀ : ℤ × ℤ) (k : ℕ) : site x₀ k 1 = x₀ + ((k : ℤ), 0) := by
  simp [site]

theorem site_succ (x₀ : ℤ × ℤ) (k i : ℕ) : site x₀ k (i + 1) = site x₀ k i + ((k : ℤ), 0) := by
  refine Prod.ext ?_ ?_ <;> simp [site]
  ring

theorem site_add_shift (x₀ : ℤ × ℤ) (k i : ℕ) :
    x₀ + ((k : ℤ), 0) + (((i : ℤ) * k), 0) = site x₀ k (i + 1) := by
  refine Prod.ext ?_ ?_ <;> simp [site]
  ring

theorem site_fst (x₀ : ℤ × ℤ) (k i : ℕ) : (site x₀ k i).1 = x₀.1 + (i : ℤ) * k := by
  simp [site]

theorem site_snd (x₀ : ℤ × ℤ) (k i : ℕ) : (site x₀ k i).2 = x₀.2 := by
  simp [site]

/-- The displacement between two grid sites is a multiple of the first basis vector. -/
theorem toPlane_site_sub (x₀ : ℤ × ℤ) (k i j : ℕ) :
    toPlane (site x₀ k j - site x₀ k i) = (((j : ℝ) - i) * k) • (!₂[1, 0] : Plane) := by
  ext m
  fin_cases m
  · simp [site, toPlane]
    ring
  · simp [site, toPlane]

/-- The sup norm of a grid site. -/
theorem supNorm_site_le (x₀ : ℤ × ℤ) (k i : ℕ) :
    Shape.supNorm (site x₀ k i) ≤ Shape.supNorm x₀ + i * k := by
  unfold Shape.supNorm site
  simp only [Prod.fst_add, Prod.snd_add, add_zero]
  have h1 : (x₀.1 + (i : ℤ) * k).natAbs ≤ x₀.1.natAbs + i * k := by
    have := Int.natAbs_add_le x₀.1 ((i : ℤ) * k)
    simpa [Int.natAbs_mul] using this
  omega

/-- The iterates of the shift by `(k, 0)` are the shifts by `(i k, 0)`. -/
theorem iterate_shift (k i : ℕ) (ω : Config) :
    (Shape.shift ((k : ℤ), 0))^[i] ω = Shape.shift (((i : ℤ) * k), 0) ω := by
  induction i with
  | zero =>
    have h0 : ((((0 : ℕ) : ℤ) * k), (0 : ℤ)) = (0 : ℤ × ℤ) := by simp
    rw [Function.iterate_zero_apply, h0, Shape.shift_zero]
  | succ i ih =>
    have h1 : (((i : ℤ) * k), (0 : ℤ)) + ((k : ℤ), 0) = ((((i + 1 : ℕ) : ℤ) * k), 0) := by
      refine Prod.ext ?_ ?_
      · simp only [Prod.fst_add]
        push_cast
        ring
      · simp
    rw [Function.iterate_succ_apply', ih, Shape.shift_shift, h1]

/-- Strict left-to-right order of contact arcs is transitive (all vectors in the open upper half-plane). -/
theorem arc_order_trans {Ks Kr Kt : Set Plane} (hKr : Kr.Nonempty) (h1 : ∀ u ∈ Ks, 0 < u 1)
    (h2 : ∀ u ∈ Kr, 0 < u 1) (h3 : ∀ u ∈ Kt, 0 < u 1)
    (hsr : ∀ u ∈ Ks, ∀ v ∈ Kr, u 0 * v 1 < v 0 * u 1) (hrt : ∀ u ∈ Kr, ∀ v ∈ Kt, u 0 * v 1 < v 0 * u 1) :
    ∀ u ∈ Ks, ∀ v ∈ Kt, u 0 * v 1 < v 0 * u 1 := by
  intro u hu v hv
  obtain ⟨w, hw⟩ := hKr
  have a1 := hsr u hu w hw
  have a2 := hrt w hw v hv
  have pu := h1 u hu
  have pw := h2 w hw
  have pv := h3 v hv
  have b1 : u 0 * w 1 * v 1 < w 0 * u 1 * v 1 := mul_lt_mul_of_pos_right a1 pv
  have b2 : w 0 * v 1 * u 1 < v 0 * w 1 * u 1 := mul_lt_mul_of_pos_right a2 pu
  have : (u 0 * v 1) * w 1 < (v 0 * u 1) * w 1 := by nlinarith
  exact lt_of_mul_lt_mul_right this pw.le

/-- Under the broader law the shape norm has derivative `f` at every point of the contact arc of a supporting
form `f` (differentiability away from the origin, and a supporting form at a point of differentiability is the
derivative). -/
theorem hasFDerivAt_of_mem_contactArc (P : Measure Config) [IsProbabilityMeasure P] (hP : BroaderLaw P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (f : Plane →L[ℝ] ℝ) (hf : IsSupporting μ f) {u : Plane}
    (hu : u ∈ contactArc μ f) : HasFDerivAt (⇑μ.1) f u := by
  have hu0 : u ≠ 0 := by
    rintro rfl
    simpa [contactArc] using hu.1
  have hd := Main.differentiableAt_of_broaderLaw P hP μ hμ u hu0
  have hsup := Convex.isSupportAt_of_mem_contactArc (μ := μ.1) (ρ := f) (show Convex.IsSupporting μ.1 f from hf) hu
  have heq := hsup.eq_fderiv μ.2 hd
  rw [heq]
  exact hd.hasFDerivAt

/-- The contact arc of a supporting form is compact. -/
theorem isCompact_contactArc (μ : PlaneNorm) (f : Plane →L[ℝ] ℝ) : IsCompact (contactArc μ f) :=
  Convex.isCompact_contactArc (μ := μ.1) f

/-- The contact arc of a supporting form is nonempty. -/
theorem contactArc_nonempty (μ : PlaneNorm) (f : Plane →L[ℝ] ℝ) (hf : IsSupporting μ f) :
    (contactArc μ f).Nonempty :=
  Convex.IsSupporting.contactArc_nonempty (μ := μ.1) (show Convex.IsSupporting μ.1 f from hf)

/-- From "for every `ε`, eventually in `N`" to one sequence `ε_N → 0`: if `a i j ≤ ε N` for all `i ≤ j ≤ N` and all
large `N`, for every `ε > 0`, then `a i j ≤ N ε_N` for all `i ≤ j ≤ N`, for a single sequence `ε_N → 0`. -/
theorem exists_seq_tendsto_zero (a : ℕ → ℕ → ℝ) (h0 : a 0 0 ≤ 0)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ i j : ℕ, i ≤ j → j ≤ N → a i j ≤ ε * N) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ N i j : ℕ, i ≤ j → j ≤ N → a i j ≤ N * e N := by
  classical
  let D : ℕ → NNReal := fun N =>
    ((Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter (fun p : ℕ × ℕ => p.1 ≤ p.2)).sup
      (fun p => (a p.1 p.2).toNNReal)
  have hD : ∀ N i j : ℕ, i ≤ j → j ≤ N → a i j ≤ (D N : ℝ) := by
    intro N i j hij hjN
    have hmem : (i, j) ∈ ((Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter
        (fun p : ℕ × ℕ => p.1 ≤ p.2)) := by
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      omega
    have := Finset.le_sup (f := fun p : ℕ × ℕ => (a p.1 p.2).toNNReal) hmem
    exact (Real.le_coe_toNNReal (a i j)).trans (by exact_mod_cast this)
  refine ⟨fun N => (D N : ℝ) / N, ?_, ?_⟩
  · rw [tendsto_order]
    refine ⟨fun c hc => Eventually.of_forall fun N => lt_of_lt_of_le hc (by positivity), fun c hc => ?_⟩
    filter_upwards [h (c / 2) (by positivity), eventually_gt_atTop 0] with N hN hN0
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN0
    have hle : (D N : ℝ) ≤ c / 2 * N := by
      have h1 : D N ≤ (c / 2 * N).toNNReal := by
        refine Finset.sup_le fun p hp => ?_
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
        exact Real.toNNReal_le_toNNReal (hN p.1 p.2 hp.2 (by omega))
      have h2 : (D N : ℝ) ≤ ((c / 2 * N).toNNReal : ℝ) := NNReal.coe_le_coe.2 h1
      rwa [Real.coe_toNNReal _ (by positivity)] at h2
    show (D N : ℝ) / N < c
    rw [div_lt_iff₀ hNpos]
    nlinarith
  · intro N i j hij hjN
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · have hi : i = 0 := by omega
      have hj : j = 0 := by omega
      subst hi
      subst hj
      simpa using h0
    · have hNr : (N : ℝ) ≠ 0 := by positivity
      have : (N : ℝ) * ((D N : ℝ) / N) = D N := by field_simp
      rw [this]
      exact hD N i j hij hjN

end AhlbergHoffman.Ordinary.ExpectedWidthBoundAux
