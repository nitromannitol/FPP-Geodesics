/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.Telescoping.Basic
public import AhlbergHoffman.A2.PartF.Route.ConeConfinement.Basic
public import AhlbergHoffman.R418.Rayb.Busemann

/-!
# Covariance of the crossing excess

`X_I(0)(θ_x ω) = v` iff `X_I(x)(ω) = v` for `x ∈ Λ`.
The event family is covariant (`B y = θ_y⁻¹ B 0`), so `y'` is a first return from `0` for `θ_x ω` iff `y' + x` is one
from `x` for `ω`; the Busemann cocycles of the canonical data are almost surely covariant, which identifies the
crossing sums.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux

namespace TelescopingAux

theorem horizLattice_add {H₀ : ℝ} {a b : Vertex} (ha : a ∈ horizLattice H₀) (hb : b ∈ horizLattice H₀) :
    a + b ∈ horizLattice H₀ := by
  obtain ⟨k, rfl⟩ := ha
  obtain ⟨l, rfl⟩ := hb
  exact ⟨k + l, by ext <;> simp [mul_add]⟩

theorem horizLattice_sub {H₀ : ℝ} {a b : Vertex} (ha : a ∈ horizLattice H₀) (hb : b ∈ horizLattice H₀) :
    a - b ∈ horizLattice H₀ := by
  obtain ⟨k, rfl⟩ := ha
  obtain ⟨l, rfl⟩ := hb
  exact ⟨k - l, by ext <;> simp [mul_sub]⟩

/-- For `x, y ∈ Λ`: `θ_x ω ∈ B y` iff `ω ∈ B (y + x)`. -/
theorem latticeShift_mem_iff {C : Canon} {J : Chart} {I : Set Slope} {H₀ : ℝ}
    {B : Vertex → Set Config} (hB : IsBinEventFamily C J H₀ I B) {x y : Vertex}
    (hx : x ∈ horizLattice H₀) (hy : y ∈ horizLattice H₀) {ω : Config} :
    latticeShift x ω ∈ B y ↔ ω ∈ B (y + x) := by
  rw [mem_iff_latticeShift_mem hB hy, mem_iff_latticeShift_mem hB (horizLattice_add hy hx),
    latticeShift_latticeShift, add_comm x y]

/-- First returns from `0` for `θ_x ω` are the first returns from `x` for `ω`, translated by `x`. -/
theorem isFirstReturn_shift_iff {C : Canon} {J : Chart} {I : Set Slope} {H₀ : ℝ}
    {B : Vertex → Set Config} (hB : IsBinEventFamily C J H₀ I B) {x : Vertex}
    (hx : x ∈ horizLattice H₀) {ω : Config} {y : Vertex} :
    IsFirstReturn H₀ B 0 (latticeShift x ω) y ↔ IsFirstReturn H₀ B x ω (y + x) := by
  constructor
  · rintro ⟨hy, hlt, hmem, hmin⟩
    refine ⟨horizLattice_add hy hx, ?_, (latticeShift_mem_iff hB hx hy).1 hmem, ?_⟩
    · simpa using hlt
    · intro z hz hxz hzB
      have hzx : z - x ∈ horizLattice H₀ := horizLattice_sub hz hx
      have h := hmin (z - x) hzx (by simpa using hxz)
        ((latticeShift_mem_iff hB hx hzx).2 (by simpa using hzB))
      simp only [Prod.fst_add, Prod.fst_sub] at h ⊢
      linarith
  · rintro ⟨hy, hlt, hmem, hmin⟩
    have hy' : y ∈ horizLattice H₀ := by simpa using horizLattice_sub hy hx
    refine ⟨hy', ?_, (latticeShift_mem_iff hB hx hy').2 hmem, ?_⟩
    · simpa using hlt
    · intro z hz hz0 hzB
      have h := hmin (z + x) (horizLattice_add hz hx) (by simpa using hz0)
        ((latticeShift_mem_iff hB hx hz).1 hzB)
      simp only [Prod.fst_add] at h
      linarith

/-- The Busemann cocycles of the canonical data are covariant under `θ_z`, almost surely. -/
theorem ae_busemann_latticeShift {P : Measure Config} (hP : AssumptionA2 P) {C : Canon}
    (hC : IsCanon P C) {r : Slope} (hr : r ∈ slopeSet P) :
    ∀ᵐ ω ∂P, ∀ z x y : Vertex, C.B r (latticeShift z ω) x y = C.B r ω (x + z) (y + z) := by
  have hB := (hC r hr).2
  have hG := (hC r hr).1.1
  have hshift : ∀ᵐ ω ∂P, ∀ z : Vertex, ∀ x : Vertex,
      IsBusemann (latticeShift z ω) (C.G r (latticeShift z ω) x) (C.B r (latticeShift z ω)) :=
    ae_all_iff.mpr fun z => (hP.ergodic.1 z).quasiMeasurePreserving.ae hB
  filter_upwards [hB, hG.2.2.1, hshift] with ω hb hcov hs z x y
  apply tendsto_nhds_unique (hs z 0 x y)
  have h := hb z (x + z) (y + z)
  convert h using 1
  funext k
  simp only [hcov, zero_add, passageTime_latticeShift, sub_add_cancel]

theorem isCrossingExcess_shift_iff {C : Canon} {J : Chart} {I : Set Slope} {H₀ : ℝ} {α β : Slope}
    {B : Vertex → Set Config} (hB : IsBinEventFamily C J H₀ I B) {x : Vertex}
    (hx : x ∈ horizLattice H₀) {ω : Config}
    (hcov : ∀ y : Vertex,
      crossingSum C α β (latticeShift x ω) 0 y = crossingSum C α β ω x (y + x)) (v : ℝ) :
    IsCrossingExcess H₀ C α β B 0 (latticeShift x ω) v ↔ IsCrossingExcess H₀ C α β B x ω v := by
  have hmem : latticeShift x ω ∈ B 0 ↔ ω ∈ B x :=
    (mem_iff_latticeShift_mem hB hx).symm
  unfold IsCrossingExcess
  rw [hmem]
  refine and_congr (imp_congr_right fun _ => ?_) Iff.rfl
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y + x, (isFirstReturn_shift_iff hB hx).1 hy, hcov y⟩
  · rintro ⟨y, hy, rfl⟩
    refine ⟨y - x, (isFirstReturn_shift_iff hB hx).2 (by simpa using hy), ?_⟩
    rw [hcov, sub_add_cancel]

end TelescopingAux

theorem Route.F316 : Stmt.F316 := by
  intro P _ hP μ hμ Q hQ C hC J hJ α β hαβ H₀ hH₀ B hB
  have hα : α ∈ slopeSet P := hQ.1 hαβ.1
  have hβ : -β ∈ slopeSet P := hQ.1 (ConeConfinementAux.neg_mem_slopeNet hQ hαβ.2.2.1)
  filter_upwards [TelescopingAux.ae_busemann_latticeShift hP hC hα,
    TelescopingAux.ae_busemann_latticeShift hP hC hβ] with ω h1 h2 x hx v
  refine TelescopingAux.isCrossingExcess_shift_iff hB hx (fun y => ?_) v
  unfold crossingSum
  rw [h1 x y 0, h2 x y 0, zero_add]

end AhlbergHoffman.A2.PartF
