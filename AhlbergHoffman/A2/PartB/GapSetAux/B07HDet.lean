/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.GapSetAux.B07HStep
public import AhlbergHoffman.A2.PartB.GapSetAux.B07Class

/-!
# The deterministic planar step for the common direction set

On the metric event, with the canonical rays `G_a`, `G_b`, the exterior reference `F_E` and their
direction sets, interior rays whose directions meet a small ball bracket every ray between them.
-/

@[expose] public section

open Filter Set Complex Real MeasureTheory
open scoped Topology
open AhlbergHoffman AhlbergHoffman.A2 AhlbergHoffman.A2.PartB AhlbergHoffman.A2.PartB.Late
open AhlbergHoffman.A2.PartB.GapSetAux

namespace AhlbergHoffman.A2.PartB.B07H

theorem finite_inter_cone {E h : ℕ → ℤ × ℤ} {A : Plane ≃ₗᵢ[ℝ] Plane} {τ τ' : ℝ}
        (hEc : ∀ᶠ k in atTop, InWestCone A τ (toPlane (E k)))
    (hhc : ∀ᶠ k in atTop, ¬ InWestCone A τ' (toPlane (h k))) (hτ : 0 < τ) (hττ : τ ≤ τ') :
    (range E ∩ range h).Finite := by
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hEc.and hhc)
  refine ((Set.finite_Iio K).image E |>.union ((Set.finite_Iio K).image h)).subset ?_
  rintro z ⟨⟨i, rfl⟩, ⟨j, hj⟩⟩
  by_cases hi : i < K
  · exact Or.inl ⟨i, hi, rfl⟩
  · by_cases hjK : j < K
    · exact Or.inr ⟨j, hjK, hj⟩
    · exfalso
      have h1 := (hK i (not_lt.mp hi)).1
      have h2 := (hK j (not_lt.mp hjK)).2
      rw [hj] at h2
      apply h2
      unfold InWestCone at h1 ⊢
      have := abs_nonneg ((A (toPlane (E i))) 1)
      have hx : 0 < -(A (toPlane (E i))) 0 := by
        by_contra hn; push Not at hn; nlinarith
      nlinarith [mul_le_mul_of_nonneg_right hττ hx.le]

theorem hdis_of_finite {g h : ℕ → ℤ × ℤ} (hg : Tendsto g atTop cofinite)
    (hf : (range g ∩ range h).Finite) :
    ∃ K : ℕ, ∀ j k, K ≤ j → K ≤ k → g j ≠ h k := by
  have e1 := hg.eventually hf.compl_mem_cofinite
  obtain ⟨K, hK⟩ := eventually_atTop.mp e1
  refine ⟨K, fun j k hj _ hjk => ?_⟩
  exact hK j hj ⟨⟨j, rfl⟩, ⟨k, hjk.symm⟩⟩

theorem hit_det {ω : Config} (hω : IsMetricConfig ω) {μ : PlaneNorm}
    {a b rE : Plane →L[ℝ] ℝ} (ha : IsSupporting μ a) (hb : IsSupporting μ b)
    (hrE : ∀ x, rE x = - a x) (hD : 0 < crossN a b)
    {Ga Gb FE : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hGaR : ∀ x, Ga ω x ∈ rays ω x) (hGbR : ∀ x, Gb ω x ∈ rays ω x)
    (hFER : ∀ x, FE ω x ∈ rays ω x)
    (hcoa : ∀ x y, Coalesce (Ga ω x) (Ga ω y)) (hcob : ∀ x y, Coalesce (Gb ω x) (Gb ω y))
    (hord : ∀ x, EndsCCW (Ga ω x) (Gb ω x) (FE ω x))
    (hdirA : ∀ x, dir (Ga ω x) ⊆ contactArc μ a) (hdirE : ∀ x, dir (FE ω x) ⊆ contactArc μ rE)
    (hdirG : ∀ x (g : ℕ → ℤ × ℤ), g ∈ rays ω x → EndsCCW (Ga ω x) g (Gb ω x) →
        dir g ⊆ contactArc μ a ∪ contactArc μ b)
    {O : Set Plane} (hO : B07.IsSmallBall O) {g₁ g₂ g : ℕ → ℤ × ℤ}
    (h₁ : g₁ ∈ gapRayClass Ga Gb ω) (h₂ : g₂ ∈ gapRayClass Ga Gb ω) (hg : g ∈ rays ω (g 0))
    (c₁ : EndsCCW (Ga ω (g 0)) g₁ g) (c₂ : EndsCCW (Ga ω (g 0)) g g₂)
    (m₁ : g₁ ∈ B07.hitSet O) (m₂ : g₂ ∈ B07.hitSet O) : g ∈ B07.hitSet O := by
  obtain ⟨A, τ₂, s, hdet, hτ₂, hcone, himA, himE, hwin⟩ := frame_props μ ha hb hrE hD
  set x := g 0 with hx
  set τ₀ := τ₂ / 2 with hτ₀def
  have hτ₀ : 0 < τ₀ := by positivity
  have h2τ : 2 * τ₀ = τ₂ := by rw [hτ₀def]; ring
  have pr : ∀ {y : ℤ × ℤ} {h : ℕ → ℤ × ℤ}, h ∈ rays ω y → Planar.IsRay Planar.squareLattice h :=
    fun hh => Glue.isRay_planar hω.1 hh.2
  have avoid : ∀ {h : ℕ → ℤ × ℤ}, Planar.IsRay Planar.squareLattice h →
      dir h ⊆ contactArc μ a ∪ contactArc μ b ∪ contactArc μ rE →
      ∀ᶠ k in atTop, ¬ InWestCone A τ₀ (toPlane (h k)) := fun hr hs =>
    eventually_not_inWestCone A hτ₀ hr.2 (fun u hu => by
      rw [h2τ]; exact hcone u (hs hu))
  have esc : ∀ {y : ℤ × ℤ} {h : ℕ → ℤ × ℤ}, h ∈ rays ω y → Tendsto h atTop cofinite :=
    fun hh => R418.Trap.tendsto_cofinite_of_mem_rays hω.1 hh
  have hLaR := hGaR x
  have hLbR := hGbR x
  have hFR := hFER x
  have c₂' : EndsCCW (Ga ω x) g₂ (Gb ω x) :=
    (endsCCW_congr_coalesce_all (hcoa (g₂ 0) x) (B07.coalesce_refl g₂) (hcob (g₂ 0) x)).1 h₂.2
  have hgap : EndsCCW (Ga ω x) g (Gb ω x) := B10.trans c₂ c₂'
  have S₁ := hdirG (g₁ 0) g₁ h₁.1 h₁.2
  have S₂ := hdirG (g₂ 0) g₂ h₂.1 h₂.2
  have S₀ := hdirG x g hg hgap
  have T : ∀ {h : Set Plane}, h ⊆ contactArc μ a ∪ contactArc μ b →
      h ⊆ contactArc μ a ∪ contactArc μ b ∪ contactArc μ rE := fun hs u hu => Or.inl (hs hu)
  obtain ⟨E, hE, hEc⟩ := exists_west_ray A (τ := τ₀ / 2) (by positivity)
  have hτ : 0 < τ₀ / 2 := by positivity
  have hττ' : τ₀ / 2 < τ₀ := by linarith
  have aLa := avoid (pr hLaR) (fun u hu => Or.inl (Or.inl (hdirA x hu)))
  have aF := avoid (pr hFR) (fun u hu => Or.inr (hdirE x hu))
  have a₁ := avoid (pr h₁.1) (T S₁)
  have a₂ := avoid (pr h₂.1) (T S₂)
  have a₀ := avoid (pr hg) (T S₀)
  -- the end order of the west ray
  have hncLF : ¬ Coalesce (Ga ω x) (FE ω x) := B10.not_coalesce_outer (hord x)
  have hfinLF := PartA.finite_range_inter_of_not_coalesce hω (B09.rays_zero hLaR)
    (B09.rays_zero hFR) hncLF
  have hEL := finite_inter_cone hEc aLa hτ hττ'.le
  have hEF := finite_inter_cone hEc aF hτ hττ'.le
  have htot := PartA.endsCCW_or_endsCCW_of_finite_intersections hE (pr hLaR) (pr hFR) hEL hfinLF hEF
  have hEL' : EndsCCW E (Ga ω x) (FE ω x) := by
    rcases htot with h | h
    · exact h
    · exfalso
      have hdisFL : ∃ K : ℕ, ∀ j k, K ≤ j → K ≤ k → FE ω x j ≠ Ga ω x k :=
        hdis_of_finite (esc hFR) (by rw [Set.inter_comm]; exact hfinLF)
      have key := no_overtake_mirror hdet hτ hττ' (pr hFR) (pr hLaR) hE hdisFL hEc aF aLa h
      obtain ⟨u, hu⟩ := (PartA.dir_nonempty_isCompact_isConnected_aux hω hLaR).1
      obtain ⟨w, hw⟩ := (PartA.dir_nonempty_isCompact_isConnected_aux hω hFR).1
      have h1 := key u hu
      have h2 : angW A u < π := by
        unfold angW
        have := Complex.arg_neg_iff.mpr (himA u (hdirA x hu))
        linarith
      have h3 : π ≤ sInf (angW A '' dir (FE ω x)) := by
        refine le_csInf ⟨_, ⟨w, hw, rfl⟩⟩ ?_
        rintro _ ⟨v, hv, rfl⟩
        unfold angW
        have := Complex.arg_nonneg_iff.mpr (himE v (hdirE x hv))
        linarith
      linarith
  have hELb : EndsCCW E (Ga ω x) (Gb ω x) := B10.outer hEL' (hord x)
  have hELg : EndsCCW E (Ga ω x) g := B10.outer hELb hgap
  have hELg2 : EndsCCW E (Ga ω x) g₂ := B10.outer hELb c₂'
  have hE1 : EndsCCW E g₁ g := (B10.inner c₁ hELg.rotate).rotate.rotate
  have hE2 : EndsCCW E g g₂ := (B10.inner c₂ hELg2.rotate).rotate.rotate
  have hd₁ : ∃ K : ℕ, ∀ j k, K ≤ j → K ≤ k → g₁ j ≠ g k :=
    hdis_of_finite (esc h₁.1) (PartA.finite_range_inter_of_not_coalesce hω
      (B09.rays_zero h₁.1) hg (B10.not_coalesce_right c₁))
  have hd₂ : ∃ K : ℕ, ∀ j k, K ≤ j → K ≤ k → g j ≠ g₂ k :=
    hdis_of_finite (esc hg) (PartA.finite_range_inter_of_not_coalesce hω
      hg (B09.rays_zero h₂.1) (B10.not_coalesce_right c₂))
  obtain ⟨hne, hcpt, hcon⟩ := PartA.dir_nonempty_isCompact_isConnected_aux hω hg
  obtain ⟨q, r, hr0, hr1, rfl⟩ := hO
  exact hit_step hdet hτ hττ' (pr h₁.1) (pr hg) (pr h₂.1) hE hd₁ hd₂ hEc a₁ a₀ a₂ hE1 hE2 hne hcpt
    hcon s (fun u hu => hwin u (by rcases hu with hu | hu; exacts [S₁ hu, S₂ hu])) hr1 m₁ m₂

end AhlbergHoffman.A2.PartB.B07H
