/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Core
public import AhlbergHoffman.Infra.Convex.Circle

/-!
# Separation of labels by the partition of a chart

Two labels of a chart with different order coordinates are separated by a member of `D_J`.
-/

@[expose] public section

open Set Filter Topology

namespace AhlbergHoffman.Bigeo.Part2

/-- The supporting functional at the boundary point of a unit direction is a continuous function of the
direction (on the unit circle). -/
theorem exists_continuousOn_supporting {μ : PlaneNorm}
    (h16 : ∀ p : Plane, μ.1 p = 1 → ∃! ρ : Plane →L[ℝ] ℝ, IsSupporting μ ρ ∧ ρ p = 1) :
    ∃ Φ : Plane → (Plane →L[ℝ] ℝ), ContinuousOn Φ (Metric.sphere (0 : Plane) 1) ∧
      ∀ u : Plane, ‖u‖ = 1 → IsSupporting μ (Φ u) ∧ (Φ u) ((μ.1 u)⁻¹ • u) = 1 ∧
        ∀ σ : Plane →L[ℝ] ℝ, IsSupporting μ σ → σ ((μ.1 u)⁻¹ • u) = 1 → σ = Φ u := by
  have hμ := μ.2
  have hP : ∀ u : Plane, ‖u‖ = 1 → μ.1 ((μ.1 u)⁻¹ • u) = 1 := by
    intro u hu
    have hu0 : u ≠ 0 := by rintro rfl; simp at hu
    have hpos := Convex.pos_of_ne_zero hμ hu0
    rw [map_smul_eq_mul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']
  choose! rho hrho using h16
  refine ⟨fun u => rho ((μ.1 u)⁻¹ • u), ?_, fun u hu => ?_⟩
  swap
  · obtain ⟨⟨h1, h2⟩, h3⟩ := hrho _ (hP u hu)
    exact ⟨h1, h2, fun σ hσ hσ1 => (h3 σ ⟨hσ, hσ1⟩)⟩
  have hK : CompactSpace {ρ : Plane →L[ℝ] ℝ | IsSupporting μ ρ} :=
    isCompact_iff_compactSpace.1 (Convex.isCompact_setOf_isSupporting hμ)
  have hmem : ∀ u : Metric.sphere (0 : Plane) 1, IsSupporting μ (rho ((μ.1 u.1)⁻¹ • u.1)) := fun u =>
    (hrho _ (hP u.1 (by simp))).1.1
  let f : Metric.sphere (0 : Plane) 1 → {ρ : Plane →L[ℝ] ℝ | IsSupporting μ ρ} :=
    fun u => ⟨rho ((μ.1 u.1)⁻¹ • u.1), hmem u⟩
  have hPc : Continuous fun u : Metric.sphere (0 : Plane) 1 => (μ.1 u.1)⁻¹ • u.1 := by
    have hn : Continuous fun u : Metric.sphere (0 : Plane) 1 => μ.1 u.1 :=
      (Convex.continuous_seminorm μ.1).comp continuous_subtype_val
    have hn' : Continuous fun u : Metric.sphere (0 : Plane) 1 => (μ.1 u.1)⁻¹ := by
      refine hn.inv₀ fun u => ?_
      have hu0 : u.1 ≠ 0 := by
        intro h; have := u.2; simp [h] at this
      exact (Convex.pos_of_ne_zero hμ hu0).ne'
    exact hn'.smul continuous_subtype_val
  have hcont : Continuous f := by
    refine continuous_of_isClosed_graph ?_
    have : Function.graph f = {p : Metric.sphere (0 : Plane) 1 ×
        {ρ : Plane →L[ℝ] ℝ | IsSupporting μ ρ} | p.2.1 ((μ.1 p.1.1)⁻¹ • p.1.1) = 1} := by
      ext ⟨u, ρ⟩
      simp only [Function.graph, mem_ofPred_eq]
      constructor
      · intro h
        rw [← h]
        exact (hrho _ (hP u.1 (by simp))).1.2
      · intro h
        have hu : ‖u.1‖ = 1 := by simp
        exact Subtype.ext ((hrho _ (hP u.1 hu)).2 ρ.1 ⟨ρ.2, h⟩).symm
    rw [this]
    exact isClosed_eq ((continuous_subtype_val.comp continuous_snd).clm_apply (hPc.comp continuous_fst))
      continuous_const
  rw [continuousOn_iff_continuous_domRestrict]
  exact continuous_subtype_val.comp hcont

/-- Any two labels of a chart with different order coordinates are separated by a member of `D_J`
("Any two distinct labels in J \ D_J are separated by some member of D_J"). The hypothesis
`h16` is `Part1.existsUnique_isSupporting`, discharged where this is used. -/
theorem exists_mem_all_between_of {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)}
    (h16 : ∀ p : Plane, μ.1 p = 1 → ∃! ρ : Plane →L[ℝ] ℝ, IsSupporting μ ρ ∧ ρ p = 1)
    {J : Chart μ D₀} (DJ : ChartPartition J) {ρ ρ' : Plane →L[ℝ] ℝ} (hρ : ρ ∈ J.arc) (hρ' : ρ' ∈ J.arc)
    (hlt : J.r ρ < J.r ρ') :
    ∃ γ ∈ DJ.all, J.r ρ < J.r γ ∧ J.r γ < J.r ρ' := by
  have hμ := μ.2
  obtain ⟨Φ, hΦc, hΦ⟩ := exists_continuousOn_supporting h16
  -- contact directions
  obtain ⟨⟨hsρ, d, hd, hd2⟩, hρl, -⟩ := hρ
  obtain ⟨⟨hsρ', d', hd', hd2'⟩, -, hρr⟩ := hρ'
  have hΦeq : ∀ (σ : Plane →L[ℝ] ℝ) (x : Plane), IsSupporting μ σ → x ∈ contactArc μ σ → Φ x = σ := by
    intro σ x hσ hx
    have hx0 : x ≠ 0 := by rintro rfl; simp [contactArc] at hx
    have hpos := Convex.pos_of_ne_zero hμ hx0
    refine ((hΦ x hx.1).2.2 σ hσ ?_).symm
    rw [map_smul, smul_eq_mul, ← hx.2, inv_mul_cancel₀ hpos.ne']
  have hΦd : Φ d = ρ := hΦeq ρ d hsρ hd
  have hΦd' : Φ d' = ρ' := hΦeq ρ' d' hsρ' hd'
  -- the path of directions
  set v : ℝ → Plane := fun t => (1 - t) • d + t • d' with hv
  have hv2 : ∀ t ∈ Icc (0 : ℝ) 1, 0 < inner ℝ J.F.e₂ (v t) := by
    intro t ht
    simp only [hv, inner_add_right, real_inner_smul_right]
    rcases eq_or_lt_of_le ht.1 with h0 | h0
    · rw [← h0]; simpa using hd2
    · nlinarith [ht.2, hd2, hd2', sub_nonneg.2 ht.2]
  have hv0 : ∀ t ∈ Icc (0 : ℝ) 1, v t ≠ 0 := by
    intro t ht h
    have := hv2 t ht
    rw [h] at this; simp at this
  set w : ℝ → Plane := fun t => ‖v t‖⁻¹ • v t with hw
  have hwn : ∀ t ∈ Icc (0 : ℝ) 1, ‖w t‖ = 1 := by
    intro t ht
    have := norm_pos_iff.2 (hv0 t ht)
    rw [hw]; simp only [norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ this.ne'
  have hwc : Continuous fun t : Icc (0 : ℝ) 1 => w t.1 := by
    have hvc : Continuous v := by
      simp only [hv]; fun_prop
    have hn' : Continuous fun t : Icc (0 : ℝ) 1 => ‖v t.1‖⁻¹ :=
      ((continuous_norm.comp hvc).comp continuous_subtype_val).inv₀ fun t =>
        (norm_pos_iff.2 (hv0 t.1 t.2)).ne'
    exact hn'.smul (hvc.comp continuous_subtype_val)
  have hw0 : w 0 = d := by
    simp [hw, hv, hd.1]
  have hw1 : w 1 = d' := by
    simp [hw, hv, hd'.1]
  let g : Icc (0 : ℝ) 1 → ℝ := fun t => J.r (Φ (w t.1))
  have hgc : Continuous g := by
    have h1 : Continuous fun t : Icc (0 : ℝ) 1 => Φ (w t.1) :=
      hΦc.comp_continuous hwc fun t => by simpa using hwn t.1 t.2
    exact (ContinuousLinearMap.apply ℝ ℝ J.F.e₁).continuous.comp h1
  have hg0 : g ⟨0, by simp⟩ = J.r ρ := by simp only [g, hw0, hΦd]
  have hg1 : g ⟨1, by simp⟩ = J.r ρ' := by simp only [g, hw1, hΦd']
  have hc : (J.r ρ + J.r ρ') / 2 ∈ Icc (g ⟨0, by simp⟩) (g ⟨1, by simp⟩) := by
    rw [hg0, hg1]; constructor <;> linarith
  obtain ⟨t, ht⟩ := intermediate_value_univ _ _ hgc hc
  set σ := Φ (w t.1) with hσ
  have hσr : J.r σ = (J.r ρ + J.r ρ') / 2 := ht
  obtain ⟨hσs, hσ1, -⟩ := hΦ (w t.1) (hwn t.1 t.2)
  have hwpos : 0 < inner ℝ J.F.e₂ (w t.1) := by
    simp only [hw, real_inner_smul_right]
    exact mul_pos (inv_pos.2 (norm_pos_iff.2 (hv0 t.1 t.2))) (hv2 t.1 t.2)
  have hσarc : σ ∈ J.arc := by
    refine ⟨⟨hσs, w t.1, ⟨hwn t.1 t.2, ?_⟩, hwpos⟩, ?_, ?_⟩
    · have hw0' : w t.1 ≠ 0 := by
        intro h; have := hwn t.1 t.2; rw [h] at this; simp at this
      have hpos := Convex.pos_of_ne_zero hμ hw0'
      have key : ∀ x : Plane, 0 < μ.1 x → σ x = μ.1 x * σ ((μ.1 x)⁻¹ • x) := by
        intro x hx
        rw [map_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hx.ne', one_mul]
      rw [key _ hpos, hσ1, mul_one]
    · show J.r J.ρl ≤ J.r σ
      have : J.r J.ρl ≤ J.r ρ := hρl
      linarith
    · show J.r σ ≤ J.r J.ρr
      have : J.r ρ' ≤ J.r J.ρr := hρr
      linarith
  -- density
  have hopen : IsOpen {τ : Plane →L[ℝ] ℝ | J.r ρ < J.r τ ∧ J.r τ < J.r ρ'} :=
    (isOpen_lt continuous_const ((ContinuousLinearMap.apply ℝ ℝ J.F.e₁).continuous)).inter
      (isOpen_lt ((ContinuousLinearMap.apply ℝ ℝ J.F.e₁).continuous) continuous_const)
  have hσin : σ ∈ {τ : Plane →L[ℝ] ℝ | J.r ρ < J.r τ ∧ J.r τ < J.r ρ'} := by
    show J.r ρ < J.r σ ∧ J.r σ < J.r ρ'
    rw [hσr]; constructor <;> linarith
  have hcl := DJ.dense hσarc
  obtain ⟨γ, hγo, hγD⟩ := mem_closure_iff.1 hcl _ hopen hσin
  exact ⟨γ, by simpa [ChartPartition.all] using hγD, hγo⟩

end AhlbergHoffman.Bigeo.Part2
