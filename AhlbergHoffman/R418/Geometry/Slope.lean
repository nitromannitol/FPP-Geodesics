/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R418.Geometry.Frame
import all AhlbergHoffman.Infra.Convex.Chart

/-!
# Slopes in a frame and directedness

For a frame `F` the slope of `u` is `⟪e₂, u⟫ / ⟪e₁, u⟫` (the chart slope of `Infra/Convex/Chart`);
in lattice coordinates it is `t / s`. A sequence directed in a set of directions of the open
half-plane `{⟪e₁, ·⟫ > 0}` eventually lies in every lattice slope cone whose open slope interval
contains those directions (`eventually_mem_slopeCone`). Conversely a contact arc is the full arc
between its two extreme slopes (`chartPoint_mem_contactArc`), so a sequence eventually in every
slope cone slightly wider than that arc is directed in it (`isDirectedIn_of_slopeCone`).

First hits of a line `{s = M}` far out lie in the tail of a path (`eventually_firstHit`), which
compares paths in disjoint slope cones (`eventuallyBelow_of_slopeCone`).
-/

@[expose] public section

open Filter Set Metric
open scoped Topology

namespace AhlbergHoffman.R418

namespace Frame

variable (F : Frame)

/-- The slope `⟪e₂, u⟫ / ⟪e₁, u⟫` of `u` in the frame. -/
noncomputable def slope (u : Plane) : ℝ := Convex.chartSlope F.e₁ F.e₂ u

theorem inner_e₁_toPlane (z : ℤ × ℤ) : inner ℝ F.e₁ (toPlane z) = ((F.R z).1 : ℝ) :=
  (F.fst_eq z).symm

theorem inner_e₂_toPlane (z : ℤ × ℤ) : inner ℝ F.e₂ (toPlane z) = ((F.R z).2 : ℝ) :=
  (F.snd_eq z).symm

theorem slope_toPlane (z : ℤ × ℤ) :
    F.slope (toPlane z) = ((F.R z).2 : ℝ) / ((F.R z).1 : ℝ) := by
  rw [slope, Convex.chartSlope, inner_e₁_toPlane, inner_e₂_toPlane]

theorem slope_smul {c : ℝ} (hc : c ≠ 0) (u : Plane) : F.slope (c • u) = F.slope u := by
  simp only [slope, Convex.chartSlope, inner_smul_right]
  rw [mul_div_mul_left _ _ hc]

theorem slope_flip (u : Plane) : F.flip.slope u = -F.slope u := by
  simp only [slope, flip_e₁, flip_e₂, Convex.chartSlope_neg]

theorem isOpen_halfPlane : IsOpen {u : Plane | 0 < inner ℝ F.e₁ u} :=
  isOpen_lt continuous_const (innerSL ℝ F.e₁).continuous

theorem continuousOn_slope : ContinuousOn F.slope {u : Plane | 0 < inner ℝ F.e₁ u} :=
  Convex.continuousOn_chartSlope _ _

theorem mem_slopeCone_iff {θ₁ θ₂ : ℝ} (z : ℤ × ℤ) :
    F.R z ∈ Planar.slopeCone θ₁ θ₂ ↔
      0 < inner ℝ F.e₁ (toPlane z) ∧ θ₁ ≤ F.slope (toPlane z) ∧ F.slope (toPlane z) ≤ θ₂ := by
  rw [slope_toPlane, inner_e₁_toPlane]
  simp only [Planar.slopeCone, mem_ofPred_eq]
  constructor
  · rintro ⟨h0, h1, h2⟩
    have h0' : (0 : ℝ) < (F.R z).1 := by exact_mod_cast h0
    exact ⟨h0', (le_div_iff₀ h0').2 h1, (div_le_iff₀ h0').2 h2⟩
  · rintro ⟨h0, h1, h2⟩
    exact ⟨by exact_mod_cast h0, (le_div_iff₀ h0).1 h1, (div_le_iff₀ h0).1 h2⟩

theorem unitDir_eq (z : ℤ × ℤ) : unitDir z = ‖toPlane z‖⁻¹ • toPlane z := rfl

theorem inner_e₁_unitDir_pos_iff {z : ℤ × ℤ} (hz : z ≠ 0) :
    0 < inner ℝ F.e₁ (unitDir z) ↔ 0 < inner ℝ F.e₁ (toPlane z) := by
  have hn : 0 < ‖toPlane z‖ := norm_pos_iff.2 (Shape.toPlane_ne_zero hz)
  rw [unitDir_eq, inner_smul_right]
  exact ⟨fun h => pos_of_mul_pos_right h (inv_pos.2 hn).le, fun h => mul_pos (inv_pos.2 hn) h⟩

theorem slope_unitDir {z : ℤ × ℤ} (hz : z ≠ 0) : F.slope (unitDir z) = F.slope (toPlane z) := by
  have hn : 0 < ‖toPlane z‖ := norm_pos_iff.2 (Shape.toPlane_ne_zero hz)
  rw [unitDir_eq, slope_smul F (inv_pos.2 hn).ne']

/-- A unit vector of the half-plane is the chart point of its slope. -/
theorem chartPoint_slope {u : Plane} (hu : ‖u‖ = 1) (h1 : 0 < inner ℝ F.e₁ u) :
    Convex.chartPoint F.e₁ F.e₂ (F.slope u) = u := by
  set a := inner ℝ F.e₁ u
  set b := inner ℝ F.e₂ u
  have hexp : u = a • F.e₁ + b • F.e₂ := Convex.frame_expand F.orth u
  have hline : F.e₁ + F.slope u • F.e₂ = a⁻¹ • u := by
    rw [slope, Convex.chartSlope]
    conv_rhs => rw [hexp]
    rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ h1.ne', one_smul]
    congr 1
    rw [div_eq_inv_mul]
  rw [Convex.chartPoint, hline, norm_smul, hu, mul_one, norm_inv, Real.norm_eq_abs,
    abs_of_pos h1, inv_inv, smul_smul, mul_inv_cancel₀ h1.ne', one_smul]

/-- **Directed sequences lie in slope cones.** If every direction of `C` lies in the half-plane
with slope in `(α, β)`, a sequence directed in `C` eventually lies in the lattice slope cone
`[α, β]` of the frame. -/
theorem eventually_mem_slopeCone {C : Set Plane} {α β : ℝ}
    (hC : ∀ u ∈ C, 0 < inner ℝ F.e₁ u ∧ α < F.slope u ∧ F.slope u < β)
    {g : ℕ → ℤ × ℤ} (hg : IsDirectedIn C g) :
    ∀ᶠ n in atTop, F.R (g n) ∈ Planar.slopeCone α β := by
  set V : Set Plane := {u | 0 < inner ℝ F.e₁ u} ∩ F.slope ⁻¹' Ioo α β with hV
  have hVo : IsOpen V := F.continuousOn_slope.isOpen_inter_preimage F.isOpen_halfPlane isOpen_Ioo
  have hCV : C ⊆ V := fun u hu => ⟨(hC u hu).1, (hC u hu).2.1, (hC u hu).2.2⟩
  filter_upwards [hg.2 (hVo.mem_nhdsSet.2 hCV), hg.1.eventually (eventually_cofinite_ne 0)]
    with n hn hn0
  obtain ⟨h1, h2, h3⟩ := hn
  rw [F.mem_slopeCone_iff, ← F.inner_e₁_unitDir_pos_iff hn0, ← F.slope_unitDir hn0]
  exact ⟨h1, h2.le, h3.le⟩

variable {F}

/-- **A contact arc is the full arc between its extreme slopes.** -/
theorem chartPoint_mem_contactArc {μ : PlaneNorm} {ρ : Plane →L[ℝ] ℝ} (hρ : IsSupporting μ ρ)
    {ulo uhi : Plane} (hulo : ulo ∈ contactArc μ ρ) (huhi : uhi ∈ contactArc μ ρ)
    (hlo1 : 0 < inner ℝ F.e₁ ulo) (hhi1 : 0 < inner ℝ F.e₁ uhi) {t : ℝ}
    (ht1 : F.slope ulo ≤ t) (ht2 : t ≤ F.slope uhi) :
    Convex.chartPoint F.e₁ F.e₂ t ∈ contactArc μ ρ := by
  set lo := F.slope ulo
  set hi := F.slope uhi
  have hle : ∀ q, ρ q ≤ μ.1 q := Convex.IsSupporting.le μ.2 hρ
  -- `e₁ + s • e₂` is a positive multiple of a contact direction of slope `s`
  have hw : ∀ u ∈ contactArc μ ρ, 0 < inner ℝ F.e₁ u →
      μ.1 (F.e₁ + F.slope u • F.e₂) = ρ (F.e₁ + F.slope u • F.e₂) := by
    intro u hu h1
    have hline : F.e₁ + F.slope u • F.e₂ = (inner ℝ F.e₁ u)⁻¹ • u := by
      set a := inner ℝ F.e₁ u with ha
      set b := inner ℝ F.e₂ u with hb
      have hexp : u = a • F.e₁ + b • F.e₂ := Convex.frame_expand F.orth u
      have hs : F.slope u = b / a := rfl
      calc F.e₁ + F.slope u • F.e₂ = a⁻¹ • (a • F.e₁ + b • F.e₂) := by
            rw [hs, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ h1.ne', one_smul,
              div_eq_inv_mul]
        _ = a⁻¹ • u := by rw [← hexp]
    rw [hline, map_smul_eq_mul, map_smul, smul_eq_mul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 h1), hu.2]
  set v := F.e₁ + t • F.e₂ with hvdef
  have hv : μ.1 v = ρ v := by
    refine le_antisymm ?_ (hle v)
    rcases eq_or_lt_of_le (ht1.trans ht2) with heq | hlt
    · have : t = lo := le_antisymm (heq ▸ ht2) ht1
      rw [hvdef, this]
      have e1 : μ.1 (F.e₁ + lo • F.e₂) = ρ (F.e₁ + lo • F.e₂) := hw ulo hulo hlo1
      exact e1.le
    · set A := (hi - t) / (hi - lo)
      set B := (t - lo) / (hi - lo)
      have hpos : 0 < hi - lo := sub_pos.2 hlt
      have hA : 0 ≤ A := div_nonneg (by linarith) hpos.le
      have hB : 0 ≤ B := div_nonneg (by linarith) hpos.le
      have hAB : A + B = 1 := by rw [← add_div]; field_simp; ring
      have hAB' : A * lo + B * hi = t := by
        simp only [A, B]; field_simp; ring
      have hvsum : v = A • (F.e₁ + lo • F.e₂) + B • (F.e₁ + hi • F.e₂) := by
        rw [hvdef]
        linear_combination (norm := module) -(hAB • F.e₁) - hAB' • F.e₂
      rw [hvsum]
      calc μ.1 (A • (F.e₁ + lo • F.e₂) + B • (F.e₁ + hi • F.e₂))
          ≤ μ.1 (A • (F.e₁ + lo • F.e₂)) + μ.1 (B • (F.e₁ + hi • F.e₂)) := map_add_le_add _ _ _
        _ = A * μ.1 (F.e₁ + lo • F.e₂) + B * μ.1 (F.e₁ + hi • F.e₂) := by
          rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg hA, abs_of_nonneg hB]
        _ = A * ρ (F.e₁ + lo • F.e₂) + B * ρ (F.e₁ + hi • F.e₂) := by
          have e1 : μ.1 (F.e₁ + lo • F.e₂) = ρ (F.e₁ + lo • F.e₂) := hw ulo hulo hlo1
          have e2 : μ.1 (F.e₁ + hi • F.e₂) = ρ (F.e₁ + hi • F.e₂) := hw uhi huhi hhi1
          rw [e1, e2]
        _ = ρ (A • (F.e₁ + lo • F.e₂) + B • (F.e₁ + hi • F.e₂)) := by
          simp only [map_add, map_smul, smul_eq_mul]
  have hn := Convex.norm_line_pos F.orth t
  refine ⟨Convex.norm_chartPoint F.orth t, ?_⟩
  have hcp : Convex.chartPoint F.e₁ F.e₂ t = ‖v‖⁻¹ • v := rfl
  rw [hcp, map_smul_eq_mul, map_smul, smul_eq_mul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.2 hn), hv]

/-- **Slope cones give directedness.** -/
theorem isDirectedIn_of_slopeCone {μ : PlaneNorm} {ρ : Plane →L[ℝ] ℝ} (hρ : IsSupporting μ ρ)
    {ulo uhi : Plane} (hulo : ulo ∈ contactArc μ ρ) (huhi : uhi ∈ contactArc μ ρ)
    (hlo1 : 0 < inner ℝ F.e₁ ulo) (hhi1 : 0 < inner ℝ F.e₁ uhi)
    (hS : ∀ u ∈ contactArc μ ρ, F.slope ulo ≤ F.slope u ∧ F.slope u ≤ F.slope uhi)
    {g : ℕ → ℤ × ℤ} (hesc : Tendsto g atTop cofinite)
    (hcone : ∀ δ > 0, ∀ᶠ n in atTop,
      F.R (g n) ∈ Planar.slopeCone (F.slope ulo - δ) (F.slope uhi + δ)) :
    IsDirectedIn (contactArc μ ρ) g := by
  refine ⟨hesc, (hasBasis_nhdsSet _).tendsto_right_iff.2 fun U ⟨hUo, hSU⟩ => ?_⟩
  set A := Convex.chartPoint F.e₁ F.e₂ ⁻¹' U
  have hAo : IsOpen A := hUo.preimage (Convex.continuous_chartPoint F.orth)
  have hIA : Icc (F.slope ulo) (F.slope uhi) ⊆ A := fun t ht =>
    hSU (chartPoint_mem_contactArc hρ hulo huhi hlo1 hhi1 ht.1 ht.2)
  obtain ⟨δ, hδ, hsub⟩ := isCompact_Icc.exists_thickening_subset_open hAo hIA
  filter_upwards [hcone (δ / 2) (half_pos hδ), hesc.eventually (eventually_cofinite_ne 0)]
    with n hn hn0
  rw [F.mem_slopeCone_iff] at hn
  obtain ⟨h1, h2, h3⟩ := hn
  have hu1 : ‖unitDir (g n)‖ = 1 := by
    rw [unitDir_eq, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (Shape.toPlane_ne_zero hn0))]
  have hpos : 0 < inner ℝ F.e₁ (unitDir (g n)) := (F.inner_e₁_unitDir_pos_iff hn0).2 h1
  rw [← F.chartPoint_slope hu1 hpos, F.slope_unitDir hn0]
  refine hsub ?_
  rw [mem_thickening_iff]
  set t := F.slope (toPlane (g n))
  have hlo := (hS ulo hulo).2
  rcases lt_or_ge t (F.slope ulo) with h | h
  · refine ⟨F.slope ulo, ⟨le_rfl, hlo⟩, ?_⟩
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  rcases lt_or_ge (F.slope uhi) t with h' | h'
  · refine ⟨F.slope uhi, ⟨hlo, le_rfl⟩, ?_⟩
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  · exact ⟨t, ⟨h, h'⟩, by simpa using hδ⟩

end Frame

/-! ### Lattice slope cones -/

theorem not_eventually_slopeCone_and {g : ℕ → ℤ × ℤ} {a b c d : ℝ} (hbc : b < c)
    (h1 : ∀ᶠ n in atTop, g n ∈ Planar.slopeCone a b)
    (h2 : ∀ᶠ n in atTop, g n ∈ Planar.slopeCone c d) : False := by
  obtain ⟨n, hn1, hn2⟩ := (h1.and h2).exists
  obtain ⟨hs, -, hb⟩ := hn1
  obtain ⟨-, hc, -⟩ := hn2
  have hs' : (0 : ℝ) < (g n).1 := by exact_mod_cast hs
  nlinarith

/-- **First hits far out lie in the tail.** -/
theorem eventually_firstHit {f : ℕ → ℤ × ℤ}
    (hf : ∀ n, Planar.squareLattice.Adj (f n) (f (n + 1)))
    (hs : Tendsto (fun n => (f n).1) atTop atTop) {p : ℤ × ℤ → Prop}
    (hp : ∀ᶠ n in atTop, p (f n)) : ∀ᶠ M in atTop, p (Planar.firstHit f M) := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hp
  obtain ⟨M₀, hM₀⟩ := Planar.exists_bound_range (fun n => (f n).1) N₀
  filter_upwards [eventually_ge_atTop M₀, eventually_ge_atTop (f 0).1] with M hM hM'
  obtain ⟨m, hm, hm1, -⟩ := Planar.firstHit_spec hf hs hM'
  rw [hm]
  refine hN₀ m ?_
  by_contra hlt
  have := hM₀ m (by omega)
  omega

/-- **Disjoint slope cones are ordered.** -/
theorem eventuallyBelow_of_slopeCone {f g : ℕ → ℤ × ℤ}
    (hf : Planar.IsRay Planar.squareLattice f) (hg : Planar.IsRay Planar.squareLattice g)
    {a b c d : ℝ} (hbc : b < c) (h1 : ∀ᶠ n in atTop, f n ∈ Planar.slopeCone a b)
    (h2 : ∀ᶠ n in atTop, g n ∈ Planar.slopeCone c d) : Planar.EventuallyBelow f g := by
  have hfs := Planar.tendsto_fst_of_eventually_mem_slopeCone hf.injective h1
  have hgs := Planar.tendsto_fst_of_eventually_mem_slopeCone hg.injective h2
  filter_upwards [eventually_firstHit hf.adj hfs h1, eventually_firstHit hg.adj hgs h2,
    eventually_ge_atTop (f 0).1, eventually_ge_atTop (g 0).1] with M hfM hgM hM1 hM2
  obtain ⟨m, hm, hm1, -⟩ := Planar.firstHit_spec hf.adj hfs hM1
  obtain ⟨m', hm', hm1', -⟩ := Planar.firstHit_spec hg.adj hgs hM2
  rw [hm] at hfM ⊢
  rw [hm'] at hgM ⊢
  obtain ⟨hs, -, hb⟩ := hfM
  obtain ⟨-, hc, -⟩ := hgM
  rw [hm1] at hs hb
  rw [hm1'] at hc
  have hs' : (0 : ℝ) < M := by exact_mod_cast hs
  have : ((f m).2 : ℝ) < (g m').2 := by nlinarith
  exact_mod_cast this

end AhlbergHoffman.R418
