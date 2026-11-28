/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R418.Geometry.Slope
public import AhlbergHoffman.R418.Metric
import all AhlbergHoffman.Infra.Convex.Chart

/-!
# The `geometry` lemma and the barrier supports

**The `geometry` lemma.** For the shape norm `μ` with a unique supporting line at
every boundary point (from `R413`, `hsmooth`):

* distinct contact sectors are disjoint, and in a half-plane chart they have the order of their
  supporting normals (`geometry_disjoint`, `geometry_order`);
* every contact sector lies in the open half-plane `{⟪e₁, ·⟫ > 0}` of some lattice frame
  (`geometry_frame`; this uses the quarter-turn symmetry of the shape, `shapeNorm_rot`);
* from either side one can choose supports whose sectors lie outside `S_ρ` and converge to the
  corresponding endpoint (`Convex.exists_seq_from_above`, `Convex.exists_seq_from_below`);
* the slopes with nontrivial contact sectors form a countable set
  (`Convex.countable_setOf_nontrivial_contactArc`);
* if `S_ρ` is a singleton and `ρₙ → ρ`, the sectors `S_{ρₙ}` converge uniformly to it
  (`Convex.eventually_forall_mem_contactArc_dist_lt_of_eq_singleton`).

**Barrier supports.** `Barriers μ ρ F` packages, for a
frame `F` whose half-plane contains `S_ρ`, the two extreme directions of `S_ρ` and two sequences of
supports approaching `ρ` from above and from below, with explicit slope windows; `Barriers.flip`
exchanges the two sides for the flipped frame. `Barriers.nonempty` constructs them.
-/

@[expose] public section

open MeasureTheory Filter Set Metric
open scoped Topology

namespace AhlbergHoffman.R418

variable {P : Measure Config} {μ : PlaneNorm} {ρ σ : Plane →L[ℝ] ℝ}

/-! ### Lemma `geometry` -/

/-- Distinct contact sectors are disjoint. -/
theorem geometry_disjoint (hsmooth : ∀ x ≠ 0, DifferentiableAt ℝ μ.1 x)
    (hρ : IsSupporting μ ρ) (hσ : IsSupporting μ σ) (hne : ρ ≠ σ) :
    Disjoint (contactArc μ ρ) (contactArc μ σ) :=
  Convex.disjoint_contactArc μ.2 hsmooth hρ hσ hne

/-- In a half-plane chart, contact sectors have the order of their supporting normals. -/
theorem geometry_order (hsmooth : ∀ x ≠ 0, DifferentiableAt ℝ μ.1 x) (F : Frame)
    (hρ : IsSupporting μ ρ) (hσ : IsSupporting μ σ) (hne : ρ ≠ σ) {u v : Plane}
    (hu : u ∈ contactArc μ ρ) (hv : v ∈ contactArc μ σ) (hu₁ : 0 < inner ℝ F.e₁ u)
    (hv₁ : 0 < inner ℝ F.e₁ v) : F.slope u < F.slope v ↔ ρ F.e₂ < σ F.e₂ :=
  Convex.chartSlope_lt_iff μ.2 hsmooth F.orth hρ hσ hne hu hv hu₁ hv₁

/-- Every contact sector lies strictly inside a coordinate half-plane, the half-plane
`{⟪e₁, ·⟫ > 0}` of a lattice frame. -/
theorem geometry_frame [IsProbabilityMeasure P] (hP : AssumptionA1 P) (hμ : IsShapeNorm P μ)
    (hsmooth : ∀ x ≠ 0, DifferentiableAt ℝ μ.1 x) (hρ : IsSupporting μ ρ) :
    ∃ F : Frame, ∀ u ∈ contactArc μ ρ, 0 < inner ℝ F.e₁ u := by
  obtain ⟨F₀, hF₀, hiid, -, -⟩ := hP
  have hJ : ∀ x : Plane, μ.1 !₂[-x 1, x 0] = μ.1 x := shapeNorm_rot hiid hμ
  obtain ⟨i, s, hs, h⟩ := Convex.exists_halfPlane_contactArc μ.2 hsmooth hJ hρ
  exact Frame.exists_pos_inner i s hs h

/-- The slopes with nontrivial contact sectors form a countable set. -/
theorem geometry_countable :
    {ρ : Plane →L[ℝ] ℝ | IsSupporting μ ρ ∧ (contactArc μ ρ).Nontrivial}.Countable :=
  Convex.countable_setOf_nontrivial_contactArc μ.2

/-- Uniform convergence to a singleton sector. -/
theorem geometry_singleton {ρn : ℕ → Plane →L[ℝ] ℝ} (hlim : Tendsto ρn atTop (𝓝 ρ)) {u₀ : Plane}
    (hS : contactArc μ ρ = {u₀}) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ w ∈ contactArc μ (ρn n), dist w u₀ < ε :=
  Convex.eventually_forall_mem_contactArc_dist_lt_of_eq_singleton hlim hS hε

/-! ### Barrier supports -/

/-- **Barrier supports** for `ρ` in a frame `F` with `S_ρ` in its half-plane: the extreme
directions `ulo, uhi` of `S_ρ`, and supports `up n` (resp. `dn n`) whose contact sectors lie in the
half-plane strictly above (resp. below) `S_ρ`, in explicit slope windows that approach `S_ρ`. -/
structure Barriers (μ : PlaneNorm) (ρ : Plane →L[ℝ] ℝ) (F : Frame) where
  supp : IsSupporting μ ρ
  ulo : Plane
  uhi : Plane
  ulo_mem : ulo ∈ contactArc μ ρ
  uhi_mem : uhi ∈ contactArc μ ρ
  inS : ∀ u ∈ contactArc μ ρ, 0 < inner ℝ F.e₁ u
  slope_mem : ∀ u ∈ contactArc μ ρ, F.slope ulo ≤ F.slope u ∧ F.slope u ≤ F.slope uhi
  up : ℕ → Plane →L[ℝ] ℝ
  dn : ℕ → Plane →L[ℝ] ℝ
  up_supp : ∀ n, IsSupporting μ (up n)
  dn_supp : ∀ n, IsSupporting μ (dn n)
  upA : ℕ → ℝ
  upB : ℕ → ℝ
  dnA : ℕ → ℝ
  dnB : ℕ → ℝ
  up_slope : ∀ n, ∀ w ∈ contactArc μ (up n),
    0 < inner ℝ F.e₁ w ∧ upA n < F.slope w ∧ F.slope w < upB n
  dn_slope : ∀ n, ∀ w ∈ contactArc μ (dn n),
    0 < inner ℝ F.e₁ w ∧ dnA n < F.slope w ∧ F.slope w < dnB n
  up_gt : ∀ n, F.slope uhi < upA n
  dn_lt : ∀ n, dnB n < F.slope ulo
  up_close : ∀ δ > 0, ∀ᶠ n in atTop, upB n < F.slope uhi + δ
  dn_close : ∀ δ > 0, ∀ᶠ n in atTop, F.slope ulo - δ < dnA n

namespace Barriers

variable {F : Frame}

/-- The barriers of the flipped frame: the two sides are exchanged. -/
noncomputable def flip (B : Barriers μ ρ F) : Barriers μ ρ F.flip where
  supp := B.supp
  ulo := B.uhi
  uhi := B.ulo
  ulo_mem := B.uhi_mem
  uhi_mem := B.ulo_mem
  inS u hu := by rw [Frame.flip_e₁]; exact B.inS u hu
  slope_mem u hu := by
    simp only [Frame.slope_flip]
    exact ⟨neg_le_neg (B.slope_mem u hu).2, neg_le_neg (B.slope_mem u hu).1⟩
  up := B.dn
  dn := B.up
  up_supp := B.dn_supp
  dn_supp := B.up_supp
  upA n := -B.dnB n
  upB n := -B.dnA n
  dnA n := -B.upB n
  dnB n := -B.upA n
  up_slope n w hw := by
    obtain ⟨h1, h2, h3⟩ := B.dn_slope n w hw
    rw [Frame.flip_e₁, Frame.slope_flip]
    exact ⟨h1, neg_lt_neg h3, neg_lt_neg h2⟩
  dn_slope n w hw := by
    obtain ⟨h1, h2, h3⟩ := B.up_slope n w hw
    rw [Frame.flip_e₁, Frame.slope_flip]
    exact ⟨h1, neg_lt_neg h3, neg_lt_neg h2⟩
  up_gt n := by rw [Frame.slope_flip]; exact neg_lt_neg (B.dn_lt n)
  dn_lt n := by rw [Frame.slope_flip]; exact neg_lt_neg (B.up_gt n)
  up_close δ hδ := (B.dn_close δ hδ).mono fun n hn => by rw [Frame.slope_flip]; linarith
  dn_close δ hδ := (B.up_close δ hδ).mono fun n hn => by rw [Frame.slope_flip]; linarith

theorem slope_ulo_le_uhi (B : Barriers μ ρ F) : F.slope B.ulo ≤ F.slope B.uhi :=
  (B.slope_mem _ B.ulo_mem).2

theorem upA_lt_upB (B : Barriers μ ρ F) (n : ℕ) : B.upA n < B.upB n := by
  obtain ⟨w, hw⟩ := Convex.IsSupporting.contactArc_nonempty (μ := μ.1) (B.up_supp n)
  obtain ⟨-, h1, h2⟩ := B.up_slope n w hw
  linarith

theorem dnA_lt_dnB (B : Barriers μ ρ F) (n : ℕ) : B.dnA n < B.dnB n := by
  obtain ⟨w, hw⟩ := Convex.IsSupporting.contactArc_nonempty (μ := μ.1) (B.dn_supp n)
  obtain ⟨-, h1, h2⟩ := B.dn_slope n w hw
  linarith

/-- The lower barrier window lies below the upper one. -/
theorem dnB_lt_upA (B : Barriers μ ρ F) (m n : ℕ) : B.dnB m < B.upA n :=
  (B.dn_lt m).trans_le (B.slope_ulo_le_uhi.trans (B.up_gt n).le)

end Barriers

/-- Supports approaching `ρ` from above, with slope windows. -/
theorem exists_up_windows (hsmooth : ∀ x ≠ 0, DifferentiableAt ℝ μ.1 x) (F : Frame)
    (hρ : IsSupporting μ ρ) (hH : ∀ u ∈ contactArc μ ρ, 0 < inner ℝ F.e₁ u) :
    ∃ uhi ∈ contactArc μ ρ, (∀ u ∈ contactArc μ ρ, F.slope u ≤ F.slope uhi) ∧
      ∃ (up : ℕ → Plane →L[ℝ] ℝ) (A B : ℕ → ℝ), (∀ n, IsSupporting μ (up n)) ∧
        (∀ n, ∀ w ∈ contactArc μ (up n), 0 < inner ℝ F.e₁ w ∧ A n < F.slope w ∧
          F.slope w < B n) ∧
        (∀ n, F.slope uhi < A n) ∧ ∀ δ > 0, ∀ᶠ n in atTop, B n < F.slope uhi + δ := by
  obtain ⟨uhi, huhi, hmax, ρn, hsupp, -, -, hwin, hclose⟩ :=
    Convex.exists_seq_from_above μ.2 hsmooth F.orth hρ hH
  have hH' : ∀ n, ∀ w ∈ contactArc μ (ρn n), 0 < inner ℝ F.e₁ w := fun n w hw => (hwin n w hw).1
  -- extreme slopes of each approaching sector
  have hcont : ∀ n, ContinuousOn F.slope (contactArc μ (ρn n)) := fun n =>
    F.continuousOn_slope.mono fun w hw => hH' n w hw
  choose wmin hwmin hmin using fun n => (Convex.isCompact_contactArc (μ := μ.1) (ρn n)).exists_isMinOn
    (Convex.IsSupporting.contactArc_nonempty (hsupp n)) (hcont n)
  choose wmax hwmax hmaxn using fun n => (Convex.isCompact_contactArc (μ := μ.1) (ρn n)).exists_isMaxOn
    (Convex.IsSupporting.contactArc_nonempty (hsupp n)) (hcont n)
  refine ⟨uhi, huhi, hmax, ρn, fun n => (F.slope uhi + F.slope (wmin n)) / 2,
    fun n => F.slope (wmax n) + 1 / ((n : ℝ) + 1), hsupp, fun n w hw => ?_, fun n => ?_,
    fun δ hδ => ?_⟩
  · have h1 := (hwin n (wmin n) (hwmin n)).2
    have h2 : F.slope (wmin n) ≤ F.slope w := hmin n hw
    have h3 : F.slope w ≤ F.slope (wmax n) := hmaxn n hw
    have h4 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    change F.slope uhi < F.slope (wmin n) at h1
    exact ⟨hH' n w hw, by linarith, by linarith⟩
  · have h1 := (hwin n (wmin n) (hwmin n)).2
    change F.slope uhi < F.slope (wmin n) at h1
    linarith
  · -- continuity of the slope at `uhi`
    have hca : ContinuousAt F.slope uhi :=
      F.continuousOn_slope.continuousAt (F.isOpen_halfPlane.mem_nhds (hH uhi huhi))
    obtain ⟨ε, hε, hεδ⟩ := Metric.continuousAt_iff.1 hca (δ / 2) (half_pos hδ)
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 / δ)
    filter_upwards [hclose ε hε, eventually_ge_atTop N₂] with n hn hn2
    have hs := hεδ (hn (wmax n) (hwmax n))
    rw [Real.dist_eq, abs_lt] at hs
    have hN : (1 : ℝ) / ((n : ℝ) + 1) < δ / 2 := by
      rw [div_lt_iff₀ (by positivity)]
      have : (N₂ : ℝ) ≤ n := by exact_mod_cast hn2
      rw [div_lt_iff₀ hδ] at hN₂
      nlinarith
    linarith [hs.2]

/-- **Barrier supports exist.** -/
theorem Barriers.nonempty (hsmooth : ∀ x ≠ 0, DifferentiableAt ℝ μ.1 x) {F : Frame}
    (hρ : IsSupporting μ ρ) (hH : ∀ u ∈ contactArc μ ρ, 0 < inner ℝ F.e₁ u) :
    Nonempty (Barriers μ ρ F) := by
  obtain ⟨uhi, huhi, hmax, up, A, B, hsupp, hwin, hgt, hclose⟩ := exists_up_windows hsmooth F hρ hH
  have hH' : ∀ u ∈ contactArc μ ρ, 0 < inner ℝ F.flip.e₁ u := hH
  obtain ⟨ulo, hulo, hmin, dn, A', B', hsupp', hwin', hgt', hclose'⟩ :=
    exists_up_windows hsmooth F.flip hρ hH'
  simp only [Frame.slope_flip, Frame.flip_e₁] at hmin hwin' hgt' hclose'
  refine ⟨
    { supp := hρ, ulo := ulo, uhi := uhi, ulo_mem := hulo, uhi_mem := huhi, inS := hH,
      slope_mem := fun u hu => ⟨by linarith [hmin u hu], hmax u hu⟩, up := up, dn := dn,
      up_supp := hsupp, dn_supp := hsupp', upA := A, upB := B, dnA := fun n => -B' n,
      dnB := fun n => -A' n, up_slope := hwin, dn_slope := fun n w hw => ?_, up_gt := hgt,
      dn_lt := fun n => by linarith [hgt' n], up_close := hclose,
      dn_close := fun δ hδ => ?_ }⟩
  · obtain ⟨h1, h2, h3⟩ := hwin' n w hw
    exact ⟨h1, by linarith, by linarith⟩
  · exact (hclose' δ hδ).mono fun n hn => by linarith

end AhlbergHoffman.R418
