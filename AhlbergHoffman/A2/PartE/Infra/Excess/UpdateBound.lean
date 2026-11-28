/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartE.Infra.Excess.CylLowering
public import AhlbergHoffman.A2.PartE.Infra.Excess.FixedSlope
public import AhlbergHoffman.A2.PartE.Infra.Excess.Lowering
public import AhlbergHoffman.A2.PartB.TransferAux.Eligibility
public import Mathlib.Data.EReal.Basic

/-!
# The excess bound after lowering a far edge

The statements hold for every ray of the cylinder; the suprema over the cylinder are taken later.

Let `G ω x` be the canonical ray, traversing the edge `e` at index `i`, let `ω' = ω^{e → s}` with `s ≤ ω e`
(both fixed-slope good), `d = ω e - s`, and let `P₁` be a path of length at most `i` different from the
prefix of `G ω x`.

* `rayExcess_update_le`: if the excess of every vertex `G ω x m` over every ray of `Cyl_x(P₁; ω)` is at
  most `c`, then the excess of every vertex `G ω' x m` over every ray of `Cyl_x(P₁; ω')` is at most `c - d`.
* `sub_nonneg_of_rayExcess_update_le`: if moreover `Cyl_x(P₁; ω')` is nonempty, then `d ≤ c`.
* `exists_ray_gt_of_iSup_rayExcess_eq_top`: if the supremum of the excesses of `g m` over the rays of
  a cylinder is infinite, then for every `K` some ray of the cylinder has excess above `K` for all large `m`.
-/

@[expose] public section

open Filter Set
open scoped NNReal Topology
open AhlbergHoffman AhlbergHoffman.A2 AhlbergHoffman.A2.PartD

namespace AhlbergHoffman.A2.PartE

/-- **S9** (per ray). Lowering the far edge `e` of the canonical ray `G ω x` lowers the excess bound over
the cylinder `Cyl_x(P₁)` by exactly the lowering `ω e - s`. -/
theorem rayExcess_update_le {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {a : Plane →L[ℝ] ℝ}
    {ω : Config} {e : Edge} {s : ℝ≥0} (hω : IsFixedSlopeGood G a ω)
    (hω' : IsFixedSlopeGood G a (Function.update ω e s)) (hs : s ≤ ω e) {x : ℤ × ℤ} {i : ℕ}
    (hi : s(G ω x i, G ω x (i + 1)) = (e : Sym2 (ℤ × ℤ))) {P₁ : List (ℤ × ℤ)}
    (hle : P₁.length ≤ i) (hne : pathPrefix (G ω x) P₁.length ≠ P₁) {c : ℝ}
    (hc : ∀ ρ ∈ cyl ω x P₁, ∀ m, rayExcess ω x (G ω x m) ρ ≤ c) :
    ∀ ρ ∈ cyl (Function.update ω e s) x P₁, ∀ m,
      rayExcess (Function.update ω e s) x (G (Function.update ω e s) x m) ρ ≤ c - ((ω e : ℝ) - s) := by
  have hgray : G ω x ∈ rays ω x := hω.2.1 x
  have hG' : G (Function.update ω e s) x = G ω x := canonicalRay_update_eq hω hω' hs hi
  have hgray' : G ω x ∈ rays (Function.update ω e s) x := hG' ▸ hω'.2.1 x
  intro ρ hρ m
  rw [hG']
  obtain ⟨hρω, hT⟩ := cyl_update_subset_of_far_edge hω.1 hω'.1 hs hgray hi hle hne ρ hρ
  have hρ' : ρ ∈ rays (Function.update ω e s) x := hρ.1
  set d : ℝ := (ω e : ℝ) - s with hd
  -- choose `M ≥ max m (i + 1)` with `c + d < 2 T_ω(g(i+1), g M)`
  have hev := PartB.Transfer.eventually_passageTime_gt hω.1 hgray
    ((c + d) / 2 + passageTime ω x (G ω x (i + 1)))
  obtain ⟨M, hMgt, hMge⟩ := (hev.and (eventually_ge_atTop (max m (i + 1)))).exists
  have hmM : m ≤ M := (le_max_left _ _).trans hMge
  have hiM : i + 1 ≤ M := (le_max_right _ _).trans hMge
  have hadd := R418.passageTime_ray_add hgray (Nat.zero_le (i + 1)) hiM
  rw [hgray.1] at hadd
  have hsmall : rayExcess ω x (G ω x M) ρ + d <
      2 * passageTime ω (G ω x (i + 1)) (G ω x M) := by
    have h1 := hc ρ hρω M
    linarith
  have hS8c := rayExcess_update_eq_sub hω.1 hω'.1 hs hgray hi hρω.1 hρ' hT hiM hsmall
  have hmono := rayExcess_mono_along_ray hgray' hρ' hmM
  have h2 := hc ρ hρω M
  simp only at hmono
  linarith

/-- If the excess bound of `rayExcess_update_le` holds and the lowered cylinder is nonempty, then the
lowering `ω e - s` is at most `c`. -/
theorem sub_nonneg_of_rayExcess_update_le {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {a : Plane →L[ℝ] ℝ}
    {ω : Config} {e : Edge} {s : ℝ≥0} (hω : IsFixedSlopeGood G a ω)
    (hω' : IsFixedSlopeGood G a (Function.update ω e s)) (hs : s ≤ ω e) {x : ℤ × ℤ} {i : ℕ}
    (hi : s(G ω x i, G ω x (i + 1)) = (e : Sym2 (ℤ × ℤ))) {P₁ : List (ℤ × ℤ)}
    (hle : P₁.length ≤ i) (hne : pathPrefix (G ω x) P₁.length ≠ P₁) {c : ℝ}
    (hc : ∀ ρ ∈ cyl ω x P₁, ∀ m, rayExcess ω x (G ω x m) ρ ≤ c)
    (hcyl : (cyl (Function.update ω e s) x P₁).Nonempty) :
    0 ≤ c - ((ω e : ℝ) - s) := by
  obtain ⟨ρ, hρ⟩ := hcyl
  have h1 := rayExcess_update_le hω hω' hs hi hle hne hc ρ hρ 0
  have h2 := rayExcess_nonneg (z := G (Function.update ω e s) x 0) hρ.1
  linarith

/-- If the supremum over a cylinder of the excesses of `g m` is infinite, then for every `K` some
ray `ρ` of the cylinder has excess above `K` over `g m` for all large `m`. -/
theorem exists_ray_gt_of_iSup_rayExcess_eq_top {ω : Config} {x : ℤ × ℤ} {g : ℕ → ℤ × ℤ}
    (hg : g ∈ rays ω x) {P₁ : List (ℤ × ℤ)}
    (htop : ⨆ (m : ℕ) (ρ : ℕ → ℤ × ℤ) (_ : ρ ∈ cyl ω x P₁), ((rayExcess ω x (g m) ρ : ℝ) : EReal) = ⊤)
    (K : ℝ) : ∃ ρ ∈ cyl ω x P₁, ∃ m₀ : ℕ, ∀ m ≥ m₀, K < rayExcess ω x (g m) ρ := by
  have hK : ((K : ℝ) : EReal) < ⨆ (m : ℕ) (ρ : ℕ → ℤ × ℤ) (_ : ρ ∈ cyl ω x P₁),
      ((rayExcess ω x (g m) ρ : ℝ) : EReal) := by
    rw [htop]
    exact EReal.coe_lt_top K
  obtain ⟨m₀, hm₀⟩ := lt_iSup_iff.1 hK
  obtain ⟨ρ, hρ⟩ := lt_iSup_iff.1 hm₀
  obtain ⟨hρcyl, hlt⟩ := lt_iSup_iff.1 hρ
  refine ⟨ρ, hρcyl, m₀, fun m hm => ?_⟩
  have h1 : K < rayExcess ω x (g m₀) ρ := EReal.coe_lt_coe_iff.1 hlt
  exact h1.trans_le (rayExcess_mono_along_ray hg hρcyl.1 hm)

end AhlbergHoffman.A2.PartE
