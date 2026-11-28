/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartE.Infra.Excess.UpdateBound
public import AhlbergHoffman.A2.PartA.Obligations.Variation
public import AhlbergHoffman.A2.PartD.Route.Psi.CutOrder

/-!
# Divergence along a ray: filters, Busemann bookkeeping, the four-ray comparison

Facts used in the proof of divergence of the excess.

* The filter `cofinite ⊓ 𝓟 V` on the lattice, along an injective sequence and in terms of the norm.
* The limiting Busemann function `limBusemann`, for a Busemann function, along coalescing rays, along a
  ray from its own root, and the excess of a vertex of a ray over another ray.
* The four-ray comparison, from the impossibility of an alternating pattern of four Busemann functions.
* A linear lower bound along a directed sequence, coalescence of linear Busemann functions, and the
  linear divergence of the difference of two limiting Busemann functions with opposite slopes.
-/

@[expose] public section

open Filter Set
open scoped Topology
open AhlbergHoffman AhlbergHoffman.A2 AhlbergHoffman.A2.PartD

namespace AhlbergHoffman.A2.PartE

/-- **S1a.** Along an injective sequence, convergence along the filter `cofinite ⊓ 𝓟 (range g)` is convergence along
`atTop` of the composition. -/
theorem tendsto_cofinite_inf_principal_range_iff {α β : Type*} {g : ℕ → α}
    (hg : Function.Injective g) (f : α → β) (l : Filter β) :
    Tendsto f (cofinite ⊓ 𝓟 (range g)) l ↔ Tendsto (fun m => f (g m)) atTop l := by
  have key : map g atTop = cofinite ⊓ 𝓟 (range g) := by
    refine le_antisymm ?_ ?_
    · rw [le_inf_iff]
      refine ⟨?_, le_principal_iff.2 (range_mem_map)⟩
      rw [← Nat.cofinite_eq_atTop]
      exact hg.tendsto_cofinite
    · intro A hA
      rw [mem_map, mem_atTop_sets] at hA
      obtain ⟨N, hN⟩ := hA
      rw [mem_inf_principal]
      have hfin : {z | z ∈ g '' (Iio N)}ᶜ ∈ (cofinite : Filter α) :=
        ((Set.finite_Iio N).image g).compl_mem_cofinite
      filter_upwards [hfin] with z hz hzr
      obtain ⟨m, rfl⟩ := hzr
      refine hN m ?_
      by_contra hlt
      exact hz ⟨m, by simpa using hlt, rfl⟩
  rw [← key, tendsto_map'_iff]
  rfl

/-- **S2a.** The limiting Busemann function of a ray is any Busemann function of it. -/
theorem limBusemann_eq_of_isBusemann {ω : Config} {ρ : ℕ → ℤ × ℤ} {B : ℤ × ℤ → ℤ × ℤ → ℝ}
    (hB : IsBusemann ω ρ B) (x z : ℤ × ℤ) : limBusemann ω ρ x z = B x z :=
  (hB x z).limUnder_eq

/-- **S2b.** Coalescing rays have the same limiting Busemann function. -/
theorem limBusemann_eq_of_coalesce {ω : Config} {ρ ρ' : ℕ → ℤ × ℤ} (hρ : IsRay ω ρ)
    (hρ' : IsRay ω ρ') (hc : Coalesce ρ ρ') (x z : ℤ × ℤ) :
    limBusemann ω ρ x z = limBusemann ω ρ' x z := by
  obtain ⟨B, hB⟩ := R418.exists_isBusemann ω hρ
  obtain ⟨B', hB'⟩ := R418.exists_isBusemann ω hρ'
  have := R418.isBusemann_eq_of_coalesce hB hB' hc
  rw [limBusemann_eq_of_isBusemann hB, limBusemann_eq_of_isBusemann hB', this]

/-- **S2c.** The limiting Busemann function of a ray from `x`, at the point `g m` of the ray, is the passage time
from `x`. -/
theorem limBusemann_self_ray {ω : Config} {x : ℤ × ℤ} {g : ℕ → ℤ × ℤ} (hg : g ∈ rays ω x) (m : ℕ) :
    limBusemann ω g x (g m) = passageTime ω x (g m) := by
  have hB := isBusemann_limBusemann hg.2 x (g m)
  have hev : ∀ᶠ k in atTop, (passageTime ω x (g k) : ℝ) - passageTime ω (g m) (g k) =
      passageTime ω x (g m) := by
    filter_upwards [eventually_ge_atTop m] with k hk
    have h1 := R418.passageTime_ray_add hg (Nat.zero_le m) hk
    rw [hg.1] at h1
    have : (passageTime ω x (g k) : ℝ) = passageTime ω x (g m) + passageTime ω (g m) (g k) := by
      exact_mod_cast h1
    linarith
  exact tendsto_nhds_unique hB (tendsto_const_nhds.congr' (hev.mono fun k hk => hk.symm))

/-- **S2d.** The excess of the vertex `g m` of a ray over `ρ` is the difference of two limiting Busemann functions. -/
theorem rayExcess_eq_limBusemann_sub {ω : Config} {x : ℤ × ℤ} {g : ℕ → ℤ × ℤ} (hg : g ∈ rays ω x)
    (ρ : ℕ → ℤ × ℤ) (m : ℕ) :
    rayExcess ω x (g m) ρ = limBusemann ω g x (g m) - limBusemann ω ρ x (g m) := by
  rw [rayExcess, limBusemann_self_ray hg]

/-- **S3.** Four-ray comparison: if the limiting Busemann functions of `g₁` and `g₃` fall below that of `g₀` by `K`
at `(x, z)`, so does that of `g₂`, when the four rays are in counterclockwise order. -/
theorem limBusemann_lt_of_endsCCW_four {ω : Config} (hω : IsMetricConfig ω)
    {g₀ g₁ g₂ g₃ : ℕ → ℤ × ℤ} (h₀ : g₀ ∈ rays ω (g₀ 0)) (h₁ : g₁ ∈ rays ω (g₁ 0))
    (h₂ : g₂ ∈ rays ω (g₂ 0)) (h₃ : g₃ ∈ rays ω (g₃ 0))
    (h012 : EndsCCW g₀ g₁ g₂) (h023 : EndsCCW g₀ g₂ g₃) (x z : ℤ × ℤ) {K : ℝ} (hK : 0 ≤ K)
    (h1 : limBusemann ω g₁ x z < limBusemann ω g₀ x z - K)
    (h3 : limBusemann ω g₃ x z < limBusemann ω g₀ x z - K) :
    limBusemann ω g₂ x z < limBusemann ω g₀ x z - K := by
  by_contra hcon
  replace hcon := not_lt.1 hcon
  -- the second alternation pattern, cyclically shifted
  set s : ℝ := (max (limBusemann ω g₁ x z) (limBusemann ω g₃ x z) +
    (limBusemann ω g₀ x z - K)) / 2 with hs
  have hm : max (limBusemann ω g₁ x z) (limBusemann ω g₃ x z) < limBusemann ω g₀ x z - K :=
    max_lt h1 h3
  have hs1 : limBusemann ω g₁ x z < s := by
    have := le_max_left (limBusemann ω g₁ x z) (limBusemann ω g₃ x z); linarith
  have hs3 : limBusemann ω g₃ x z < s := by
    have := le_max_right (limBusemann ω g₁ x z) (limBusemann ω g₃ x z); linarith
  have hs0 : s < limBusemann ω g₀ x z := by linarith
  have hs2 : s < limBusemann ω g₂ x z := by linarith
  have h013 : EndsCCW g₀ g₁ g₃ := PartA.endsCCW_trans h012 h023
  have h123 : EndsCCW g₁ g₂ g₃ :=
    (PartA.endsCCW_trans h023.rotate h012.rotate.rotate).rotate.rotate
  have h130 : EndsCCW g₁ g₃ g₀ := h013.rotate
  have hg' : ∀ i, (![g₁, g₂, g₃, g₀] : Fin 4 → ℕ → ℤ × ℤ) i ∈
      rays ω ((![g₁, g₂, g₃, g₀] : Fin 4 → ℕ → ℤ × ℤ) i 0) := by
    intro i; fin_cases i
    · exact h₁
    · exact h₂
    · exact h₃
    · exact h₀
  have hB : ∀ i, IsBusemann ω ((![g₁, g₂, g₃, g₀] : Fin 4 → ℕ → ℤ × ℤ) i)
      ((![limBusemann ω g₁, limBusemann ω g₂, limBusemann ω g₃, limBusemann ω g₀] :
        Fin 4 → ℤ × ℤ → ℤ × ℤ → ℝ) i) := by
    intro i; fin_cases i
    · exact isBusemann_limBusemann h₁.2
    · exact isBusemann_limBusemann h₂.2
    · exact isBusemann_limBusemann h₃.2
    · exact isBusemann_limBusemann h₀.2
  exact PartA.not_busemann_alternate hω hg' h123 h130 hB x z s ⟨hs1, hs2, hs3, hs0⟩

/-- **S4a.** A linear functional positive on a compact set of directions is bounded below by `c ‖·‖` along a
sequence directed in that set. -/
theorem exists_linear_lower_bound_of_directed {S : Set Plane} (hS : IsCompact S) (hne : S.Nonempty)
    {g : ℕ → ℤ × ℤ} (hg : R418.IsDirectedIn S g) (L : Plane →L[ℝ] ℝ) (hL : ∀ u ∈ S, 0 < L u) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k in atTop, c * ‖toPlane (g k)‖ ≤ L (toPlane (g k)) := by
  obtain ⟨u, hu, hmin⟩ := hS.exists_isMinOn hne L.continuous.continuousOn
  have hc : 0 < L u / 2 := half_pos (hL u hu)
  have hU : {v : Plane | L u / 2 < L v} ∈ 𝓝ˢ S :=
    (isOpen_lt continuous_const L.continuous).mem_nhdsSet.mpr fun v hv =>
      lt_of_lt_of_le (half_lt_self (hL u hu)) (hmin hv)
  refine ⟨L u / 2, hc, ?_⟩
  filter_upwards [hg.2 hU, hg.1.eventually (Filter.eventually_cofinite_ne 0)] with k hk hkg
  have hng : toPlane (g k) ≠ 0 := by
    intro hz
    apply hkg
    have h₀ := congrArg (fun v : Plane => v 0) hz
    have h₁ := congrArg (fun v : Plane => v 1) hz
    simp [toPlane] at h₀ h₁
    exact Prod.ext h₀ h₁
  have hn : 0 < ‖toPlane (g k)‖ := norm_pos_iff.mpr hng
  change L u / 2 < L (unitDir (g k)) at hk
  rw [unitDir, map_smul, smul_eq_mul] at hk
  calc
    L u / 2 * ‖toPlane (g k)‖ ≤
        (‖toPlane (g k)‖⁻¹ * L (toPlane (g k))) * ‖toPlane (g k)‖ :=
      mul_le_mul_of_nonneg_right hk.le hn.le
    _ = L (toPlane (g k)) := by field_simp

/-- **S4b.** Linearity of the Busemann function to `ρ` passes to a coalescing ray. -/
theorem busemannLinearTo_of_coalesce {ω : Config} {g g' : ℕ → ℤ × ℤ} {ρ : Plane →L[ℝ] ℝ}
    (h : BusemannLinearTo ω g ρ) (hc : Coalesce g g') : BusemannLinearTo ω g' ρ := by
  obtain ⟨B, hB, hl⟩ := h
  exact ⟨B, R418.IsBusemann.of_coalesce hB hc, hl⟩

/-- **S4c.** For a supporting functional `a`, the limiting Busemann functions of a ray of slope `a` and a ray of
slope `-a` differ by an amount tending to `+∞` along the first ray. -/
theorem tendsto_limBusemann_sub_neg_atTop {ω : Config} (hω : IsMetricConfig ω) {μ : PlaneNorm}
    {a : Plane →L[ℝ] ℝ} (ha : IsSupporting μ a) {x : ℤ × ℤ} {ga gm : ℕ → ℤ × ℤ}
    (hga : ga ∈ rays ω x) (hla : BusemannLinearTo ω ga a)
    (hlm : BusemannLinearTo ω gm (-a)) (hdir : dir ga ⊆ contactArc μ a) :
    Tendsto (fun m => limBusemann ω ga x (ga m) - limBusemann ω gm x (ga m)) atTop atTop := by
  obtain ⟨Ba, hBa, hAa⟩ := hla
  obtain ⟨Bm, hBm, hAm⟩ := hlm
  have hco : ∀ B : ℤ × ℤ → ℤ × ℤ → ℝ, IsCocycle B → ∀ y z, B y z = B 0 z - B 0 y := by
    intro B hB y z
    have h1 := hB y 0 z
    have h2 := hB y y y
    have h3 := hB 0 y y
    have h4 := hB y 0 y
    have h5 := hB 0 y 0
    have h6 := hB 0 0 0
    linarith
  have hcA := hco Ba (isCocycle_of_isBusemann hBa)
  have hcM := hco Bm (isCocycle_of_isBusemann hBm)
  have hesc : Tendsto ga atTop cofinite := R418.Deductions.tendsto_cofinite_of_isRay hω.1 hga.2
  have hdirected : R418.IsDirectedIn (contactArc μ a) ga :=
    R418.Deductions.isDirectedIn_of_dir_subset hesc hdir
  obtain ⟨c, hc, hlin⟩ := exists_linear_lower_bound_of_directed (S := contactArc μ a)
    (Convex.isCompact_contactArc a) (Convex.IsSupporting.contactArc_nonempty ha) hdirected a
    (fun u hu => by
      have hu0 : u ≠ 0 := by rintro rfl; simpa using hu.1
      have : 0 < μ.1 u := lt_of_le_of_ne (apply_nonneg _ _) (fun h => hu0 (μ.2 u h.symm))
      rw [← hu.2]; exact this)
  have hnorm : Tendsto (fun m => ‖toPlane (ga m)‖) atTop atTop :=
    R418.tendsto_norm_toPlane_cofinite.comp hesc
  have hA : Tendsto (fun m => |Ba 0 (ga m) - a (toPlane (ga m))| / ‖toPlane (ga m)‖) atTop (𝓝 0) :=
    hAa.comp hesc
  have hM : Tendsto (fun m => |Bm 0 (ga m) - (-a) (toPlane (ga m))| / ‖toPlane (ga m)‖) atTop
      (𝓝 0) := hAm.comp hesc
  have hev : ∀ᶠ m in atTop, |Ba 0 (ga m) - a (toPlane (ga m))| / ‖toPlane (ga m)‖ +
      |Bm 0 (ga m) - (-a) (toPlane (ga m))| / ‖toPlane (ga m)‖ < c := by
    have := hA.add hM
    rw [add_zero] at this
    exact this.eventually (gt_mem_nhds hc)
  have hlow : Tendsto (fun m => c * ‖toPlane (ga m)‖ + (-(Ba 0 x - Bm 0 x))) atTop atTop :=
    (hnorm.const_mul_atTop hc).atTop_add tendsto_const_nhds
  refine tendsto_atTop_mono' atTop ?_ hlow
  filter_upwards [hev, hlin, hnorm.eventually_gt_atTop 0] with m h1 h2 h3
  rw [← add_div, div_lt_iff₀ h3] at h1
  rw [limBusemann_eq_of_isBusemann hBa, limBusemann_eq_of_isBusemann hBm, hcA x (ga m), hcM x (ga m)]
  have e1 := le_abs_self (Ba 0 (ga m) - a (toPlane (ga m)))
  have e2 := neg_abs_le (Ba 0 (ga m) - a (toPlane (ga m)))
  have e3 := le_abs_self (Bm 0 (ga m) - (-a) (toPlane (ga m)))
  have e4 := neg_abs_le (Bm 0 (ga m) - (-a) (toPlane (ga m)))
  simp only [neg_apply] at e3 e4 h1
  nlinarith

end AhlbergHoffman.A2.PartE
