/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core.Strip
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Infra.Convex.Basic

/-! # Contact arcs along a convergent sequence of functionals

A primitive integer normal positive on all contact arcs of `s n` for large `n` and of the limit `r`.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartC

open AhlbergHoffman

theorem expectationGeom_coord_le (z : Plane) (i : Fin 2) : |z i| ≤ ‖z‖ := by
  have := PiLp.norm_apply_le z i
  simpa using this

theorem expectationGeom_continuous_mu (μ : PlaneNorm) : Continuous μ.1 :=
  AhlbergHoffman.Convex.continuous_seminorm μ.1

theorem expectationGeom_isCompact_contactArc (μ : PlaneNorm) (r : Plane →L[ℝ] ℝ) :
    IsCompact (contactArc μ r) := by
  have hc : IsCompact (Metric.sphere (0 : Plane) 1) := isCompact_sphere 0 1
  refine hc.of_isClosed_subset ?_ ?_
  · have : IsClosed {x : Plane | μ.1 x = r x} :=
      isClosed_eq (expectationGeom_continuous_mu μ) r.continuous
    have h2 : IsClosed (Metric.sphere (0 : Plane) 1) := Metric.isClosed_sphere
    have : contactArc μ r = Metric.sphere (0 : Plane) 1 ∩ {x : Plane | μ.1 x = r x} := by
      ext x; simp [contactArc]
    rw [this]
    exact h2.inter ‹_›
  · intro x hx; simpa using hx.1

theorem expectationGeom_pos_on_arc {μ : PlaneNorm} {r : Plane →L[ℝ] ℝ} {z : Plane}
    (hz : z ∈ contactArc μ r) : 0 < r z := by
  obtain ⟨h1, h2⟩ := hz
  rw [← h2]
  have : μ.1 z ≠ 0 := fun h => by
    have := μ.2 z h
    simp [this] at h1
  exact lt_of_le_of_ne (apply_nonneg _ _) (Ne.symm this)

theorem expectationGeom_primitive_of_pos {μ : PlaneNorm} (r : Plane →L[ℝ] ℝ) :
    ∃ ξ : ℤ × ℤ, IsPrimitiveVec ξ ∧
      ∀ z ∈ contactArc μ r, 0 < (ξ.1 : ℝ) * z 0 + (ξ.2 : ℝ) * z 1 := by
  by_cases hne : (contactArc μ r).Nonempty
  swap
  · refine ⟨(1, 0), by simp [IsPrimitiveVec], fun z hz => ?_⟩
    exact absurd ⟨z, hz⟩ hne
  obtain ⟨z0, hz0, hmin⟩ := (expectationGeom_isCompact_contactArc μ r).exists_isMinOn hne
    r.continuous.continuousOn
  set δ := r z0 with hδ
  have hδpos : 0 < δ := expectationGeom_pos_on_arc hz0
  have hge : ∀ z ∈ contactArc μ r, δ ≤ r z := fun z hz => hmin hz
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / δ)
  have hNδ : 2 < (N : ℝ) * δ := by
    have := (div_lt_iff₀ hδpos).1 hN
    linarith
  set c := r (EuclideanSpace.single 0 1)
  set d := r (EuclideanSpace.single 1 1)
  have hr : ∀ z : Plane, r z = c * z 0 + d * z 1 := by
    intro z
    have : z = z 0 • EuclideanSpace.single 0 (1 : ℝ) + z 1 • EuclideanSpace.single 1 (1 : ℝ) := by
      ext i; fin_cases i <;> simp
    conv_lhs => rw [this]
    simp [mul_comm, c, d]
  set q : ℤ × ℤ := (⌊N * c⌋, ⌊N * d⌋) with hq
  have hpos : ∀ z ∈ contactArc μ r, 0 < (q.1 : ℝ) * z 0 + (q.2 : ℝ) * z 1 := by
    intro z hz
    have h0 := expectationGeom_coord_le z 0
    have h1 := expectationGeom_coord_le z 1
    rw [hz.1] at h0 h1
    have e := hge z hz
    rw [hr] at e
    have f0 := Int.floor_le (N * c)
    have f1 := Int.floor_le (N * d)
    have g0 := Int.lt_floor_add_one (N * c)
    have g1 := Int.lt_floor_add_one (N * d)
    have a0 := abs_le.1 h0
    have a1 := abs_le.1 h1
    simp only [hq]
    nlinarith [mul_nonneg (sub_nonneg.2 f0) (sub_nonneg.2 a0.2),
      mul_nonneg (sub_nonneg.2 f0) (sub_nonneg.2 (neg_le_iff_add_nonneg.1 a0.1)),
      mul_nonneg (sub_nonneg.2 f1) (sub_nonneg.2 a1.2),
      mul_nonneg (sub_nonneg.2 f1) (sub_nonneg.2 (neg_le_iff_add_nonneg.1 a1.1)),
      mul_nonneg (sub_nonneg.2 g0.le) (sub_nonneg.2 a0.2),
      mul_nonneg (sub_nonneg.2 g0.le) (sub_nonneg.2 (neg_le_iff_add_nonneg.1 a0.1)),
      mul_nonneg (sub_nonneg.2 g1.le) (sub_nonneg.2 a1.2),
      mul_nonneg (sub_nonneg.2 g1.le) (sub_nonneg.2 (neg_le_iff_add_nonneg.1 a1.1))]
  have hq0 : q ≠ 0 := by
    intro h0
    have := hpos z0 hz0
    simp [h0] at this
  set g : ℕ := Int.gcd q.1 q.2 with hg
  have hgpos : 0 < g := by
    rcases Nat.eq_zero_or_pos g with h | h
    · exfalso; apply hq0
      have := Int.gcd_eq_zero_iff.1 h
      exact Prod.ext this.1 this.2
    · exact h
  obtain ⟨a, ha⟩ := Int.gcd_dvd_left q.1 q.2
  obtain ⟨b, hb⟩ := Int.gcd_dvd_right q.1 q.2
  have hprim : IsPrimitiveVec (a, b) := by
    unfold IsPrimitiveVec
    have h := Int.gcd_mul_left (g : ℤ) a b
    rw [← ha, ← hb] at h
    simp only at h ⊢
    rw [← hg] at h
    have : (g : ℕ) = g * Int.gcd a b := by simpa [Int.gcd_natCast_natCast] using h
    have h2 : g * Int.gcd a b = g * 1 := by omega
    exact Nat.eq_of_mul_eq_mul_left hgpos h2
  refine ⟨(a, b), hprim, fun z hz => ?_⟩
  have := hpos z hz
  have hg' : (0 : ℝ) < g := by exact_mod_cast hgpos
  have e : (q.1 : ℝ) * z 0 + (q.2 : ℝ) * z 1 = g * ((a : ℝ) * z 0 + (b : ℝ) * z 1) := by
    have h1 : (q.1 : ℝ) = g * a := by exact_mod_cast ha
    have h2 : (q.2 : ℝ) = g * b := by exact_mod_cast hb
    rw [h1, h2]; ring
  rw [e] at this
  by_contra h
  rw [not_lt] at h
  nlinarith

theorem expectationGeom_eventually_primitive_pos {μ : PlaneNorm} {r : Plane →L[ℝ] ℝ}
    {s : ℕ → Plane →L[ℝ] ℝ} (hlim : Tendsto s atTop (𝓝 r)) :
    ∃ ξ : ℤ × ℤ, IsPrimitiveVec ξ ∧ ∀ᶠ n in atTop,
      ∀ z ∈ contactArc μ (s n) ∪ contactArc μ r, 0 < (ξ.1 : ℝ) * z 0 + (ξ.2 : ℝ) * z 1 := by
  obtain ⟨ξ, hξ, hpos⟩ := expectationGeom_primitive_of_pos (μ := μ) r
  refine ⟨ξ, hξ, ?_⟩
  have key : ∀ᶠ n in atTop, ∀ z ∈ contactArc μ (s n),
      0 < (ξ.1 : ℝ) * z 0 + (ξ.2 : ℝ) * z 1 := by
    by_contra hcon
    have hf : ∃ᶠ n in atTop, ∃ z ∈ contactArc μ (s n),
        ¬ 0 < (ξ.1 : ℝ) * z 0 + (ξ.2 : ℝ) * z 1 := by
      rw [Filter.not_eventually] at hcon
      refine hcon.mono fun n hn => ?_
      simpa using hn
    obtain ⟨φ, hφ, hφp⟩ := Filter.extraction_of_frequently_atTop hf
    choose z hz hzn using hφp
    have hsph : ∀ n, z n ∈ Metric.sphere (0 : Plane) 1 := fun n => by
      simpa using (hz n).1
    obtain ⟨w, hw, ψ, hψ, hlimψ⟩ :=
      (isCompact_sphere (0 : Plane) 1).tendsto_subseq hsph
    have hwn : ‖w‖ = 1 := by simpa using hw
    have hs : Tendsto (fun n => s (φ (ψ n))) atTop (𝓝 r) :=
      hlim.comp ((hφ.tendsto_atTop).comp hψ.tendsto_atTop)
    have h1 : Tendsto (fun n => s (φ (ψ n)) (z (ψ n))) atTop (𝓝 (r w)) :=
      (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := Plane) (F := ℝ)).continuous.tendsto (r, w)
        |>.comp (hs.prodMk_nhds hlimψ)
    have h2 : Tendsto (fun n => μ.1 (z (ψ n))) atTop (𝓝 (μ.1 w)) :=
      ((expectationGeom_continuous_mu μ).tendsto w).comp hlimψ
    have h3 : (fun n => μ.1 (z (ψ n))) = fun n => s (φ (ψ n)) (z (ψ n)) :=
      funext fun n => (hz (ψ n)).2
    rw [h3] at h2
    have hwr : w ∈ contactArc μ r := ⟨hwn, tendsto_nhds_unique h2 h1⟩
    have hcl : Tendsto (fun n => (ξ.1 : ℝ) * z (ψ n) 0 + (ξ.2 : ℝ) * z (ψ n) 1) atTop
        (𝓝 ((ξ.1 : ℝ) * w 0 + (ξ.2 : ℝ) * w 1)) := by
      have hc : Continuous fun x : Plane => (ξ.1 : ℝ) * x 0 + (ξ.2 : ℝ) * x 1 := by fun_prop
      exact (hc.tendsto w).comp hlimψ
    have hle : (ξ.1 : ℝ) * w 0 + (ξ.2 : ℝ) * w 1 ≤ 0 :=
      le_of_tendsto hcl (Eventually.of_forall fun n => not_lt.1 (hzn (ψ n)))
    exact absurd (hpos w hwr) (not_lt.2 hle)
  filter_upwards [key] with n hn z hz
  rcases hz with hz | hz
  · exact hn z hz
  · exact hpos z hz

end AhlbergHoffman.A2.PartC
