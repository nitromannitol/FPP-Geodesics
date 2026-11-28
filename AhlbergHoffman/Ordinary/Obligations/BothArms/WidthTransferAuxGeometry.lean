/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.UnitDir
public import AhlbergHoffman.Statements.ToPlane
import AhlbergHoffman.Infra.Shape.Theorem

/-!
# Width transfer: deep visits of a ray with directions in a compact upper set

Source: Part I, Section 11 (at every sufficiently late vertex of either ray
`x₂ ≥ ε |x|`, by the compact upper contact).

* `WidthTransferAux.exists_pos_le_snd`: on a compact set of unit vectors with positive second coordinate the second
  coordinate is bounded below by a positive constant;
* `WidthTransferAux.eventually_deep`: an injective path whose accumulation directions lie in such a set eventually
  satisfies `|g i| ≥ R₀` and `ε |g i| ≤ (g i)₂` for any `ε` below that constant.
-/

public section

open Filter Set Topology

namespace AhlbergHoffman.Ordinary.WidthTransferAux

open AhlbergHoffman

/-- A compact set of vectors with positive second coordinate has a positive lower bound for it. -/
theorem exists_pos_le_snd {K : Set Plane} (hKc : IsCompact K) (hK : ∀ u ∈ K, 0 < u 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ u ∈ K, c ≤ u 1 := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, fun u hu => absurd hu (Set.notMem_empty u)⟩
  · have hcont : Continuous fun u : Plane => u 1 := (EuclideanSpace.proj (1 : Fin 2)).continuous
    obtain ⟨u₀, hu₀, hmin⟩ := hKc.exists_isMinOn hne hcont.continuousOn
    exact ⟨u₀ 1, hK u₀ hu₀, fun u hu => hmin hu⟩

/-- The second coordinate of the normalised point is the second coordinate over the norm. -/
theorem unitDir_apply_one (z : ℤ × ℤ) : unitDir z 1 = ‖toPlane z‖⁻¹ * (z.2 : ℝ) := by
  simp [unitDir, toPlane]

/-- A path that is injective has eventually arbitrarily large norms. -/
theorem eventually_le_norm {g : ℕ → ℤ × ℤ} (hg : Function.Injective g) (R : ℝ) :
    ∀ᶠ i in atTop, R ≤ ‖toPlane (g i)‖ := by
  have h : Tendsto g atTop cofinite := by
    have := hg.tendsto_cofinite
    rwa [Nat.cofinite_eq_atTop] at this
  exact (Shape.tendsto_norm_toPlane_cofinite.comp h).eventually_ge_atTop R

/-- An injective path whose accumulation directions lie in a set on which the second coordinate is at least `c`
eventually has `ε |g i| ≤ (g i)₂` for every `ε < c`. -/
theorem eventually_snd_ge {g : ℕ → ℤ × ℤ} (hg : Function.Injective g) {K : Set Plane} (hdir : dir g ⊆ K)
    {c : ℝ} (hc : ∀ u ∈ K, c ≤ u 1) {ε : ℝ} (hε : ε < c) :
    ∀ᶠ i in atTop, ε * ‖toPlane (g i)‖ ≤ ((g i).2 : ℝ) := by
  by_contra hcon
  have hfreq : ∃ᶠ i in atTop, ¬ (ε * ‖toPlane (g i)‖ ≤ ((g i).2 : ℝ)) := not_eventually.1 hcon
  have hpos := eventually_le_norm hg 1
  have hfreq' : ∃ᶠ i in atTop, unitDir (g i) ∈
      Metric.sphere (0 : Plane) 1 ∩ {u : Plane | u 1 ≤ ε} := by
    refine (hfreq.and_eventually hpos).mono fun i ⟨hi, hi1⟩ => ?_
    have hn : 0 < ‖toPlane (g i)‖ := lt_of_lt_of_le one_pos hi1
    refine ⟨?_, ?_⟩
    · rw [mem_sphere_zero_iff_norm, unitDir, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
    · show unitDir (g i) 1 ≤ ε
      rw [unitDir_apply_one, inv_mul_eq_div, div_le_iff₀ hn]
      linarith [not_le.1 hi]
  have hcomp : IsCompact (Metric.sphere (0 : Plane) 1 ∩ {u : Plane | u 1 ≤ ε}) := by
    refine (isCompact_sphere (0 : Plane) 1).inter_right ?_
    exact isClosed_le (EuclideanSpace.proj (1 : Fin 2)).continuous continuous_const
  obtain ⟨u, ⟨hu1, hu2⟩, hclu⟩ := hcomp.exists_mapClusterPt_of_frequently hfreq'
  have hudir : u ∈ dir g := ⟨mem_sphere_zero_iff_norm.1 hu1, hclu⟩
  have := hc u (hdir hudir)
  have hu2' : u 1 ≤ ε := hu2
  linarith

/-- Deep visits: an injective path with accumulation directions in a set on which the second coordinate is at least
`c` eventually has `R₀ ≤ |g i|` and `ε |g i| ≤ (g i)₂` for every `ε < c`. -/
theorem eventually_deep {g : ℕ → ℤ × ℤ} (hg : Function.Injective g) {K : Set Plane} (hdir : dir g ⊆ K)
    {c : ℝ} (hc : ∀ u ∈ K, c ≤ u 1) {ε : ℝ} (hε : ε < c) (R₀ : ℝ) :
    ∀ᶠ i in atTop, R₀ ≤ ‖toPlane (g i)‖ ∧ ε * ‖toPlane (g i)‖ ≤ ((g i).2 : ℝ) :=
  (eventually_le_norm hg R₀).and (eventually_snd_ge hg hdir hc hε)

end AhlbergHoffman.Ordinary.WidthTransferAux
