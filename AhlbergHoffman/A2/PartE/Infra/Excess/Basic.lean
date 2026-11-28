/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R418.Basic.Geodesic
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Order.MonotoneConvergence

/-!
# The excess of a vertex over a ray, and a compactness exchange

For a ray `ρ`, `limBusemann ω ρ x z = lim_k [T(x, ρ_k) - T(z, ρ_k)]` is its Busemann function
(`isBusemann_limBusemann`) and `rayExcess ω x z ρ = T(x, z) - B_ρ(x, z)` is the excess of `z` over `ρ`
seen from `x`.

* `antitone_excessSeq`, `rayExcess_eq_iInf`, `rayExcess_nonneg`: for a ray `ρ` from `x`, the sequence
  `f_k = T(x, z) + T(z, ρ_k) - T(x, ρ_k)` is nonincreasing and nonnegative, and `rayExcess` is its infimum.
* `rayExcess_mono_along_ray`: for two rays `g, ρ` from `x`, `m ↦ rayExcess ω x (g m) ρ` is nondecreasing.
* `iSup_iInf_eq_iInf_iSup_of_compact`: Dini-type exchange of `sup` over a compact set and `inf` over a
  nonincreasing sequence of upper semicontinuous `[0, ∞]`-valued functions.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open AhlbergHoffman

namespace AhlbergHoffman.A2.PartE

/-- `B_ρ(x, z)`: the Busemann function of the ray `ρ`, `lim_k [T(x, ρ_k) - T(z, ρ_k)]`. -/
noncomputable def limBusemann (ω : Config) (ρ : ℕ → ℤ × ℤ) (x z : ℤ × ℤ) : ℝ :=
  limUnder atTop fun k => (passageTime ω x (ρ k) : ℝ) - passageTime ω z (ρ k)

/-- `T(x, z) - B_ρ(x, z)`: the excess of `z` over the ray `ρ` seen from `x`. -/
noncomputable def rayExcess (ω : Config) (x z : ℤ × ℤ) (ρ : ℕ → ℤ × ℤ) : ℝ :=
  (passageTime ω x z : ℝ) - limBusemann ω ρ x z

theorem isBusemann_limBusemann {ω : Config} {ρ : ℕ → ℤ × ℤ} (hρ : IsRay ω ρ) :
    IsBusemann ω ρ (limBusemann ω ρ) := by
  obtain ⟨B, hB⟩ := R418.exists_isBusemann ω hρ
  intro x y
  rw [limBusemann, (hB x y).limUnder_eq]
  exact hB x y

theorem antitone_excessSeq {ω : Config} {x : ℤ × ℤ} {ρ : ℕ → ℤ × ℤ} (hρ : ρ ∈ rays ω x)
    (z : ℤ × ℤ) :
    Antitone fun k => (passageTime ω x z : ℝ) + passageTime ω z (ρ k) - passageTime ω x (ρ k) := by
  refine antitone_nat_of_succ_le fun k => ?_
  have h1 := R418.passageTime_ray_add hρ (Nat.zero_le k) (Nat.le_succ k)
  rw [hρ.1] at h1
  have h2 := R418.passageTime_tri ω z (ρ k) (ρ (k + 1))
  have h3 := R418.passageTime_comm ω (ρ k) (ρ (k + 1))
  linarith

theorem rayExcess_eq_iInf {ω : Config} {x z : ℤ × ℤ} {ρ : ℕ → ℤ × ℤ} (hρ : ρ ∈ rays ω x) :
    rayExcess ω x z ρ =
      ⨅ k : ℕ, ((passageTime ω x z : ℝ) + passageTime ω z (ρ k) - passageTime ω x (ρ k)) := by
  have hB := isBusemann_limBusemann hρ.2 x z
  have hlim : Tendsto (fun k => (passageTime ω x z : ℝ) + passageTime ω z (ρ k) -
      passageTime ω x (ρ k)) atTop (𝓝 (rayExcess ω x z ρ)) := by
    have := (tendsto_const_nhds (x := (passageTime ω x z : ℝ))).sub hB
    refine this.congr fun k => ?_
    ring
  have hbdd : BddBelow (Set.range fun k => (passageTime ω x z : ℝ) + passageTime ω z (ρ k) -
      passageTime ω x (ρ k)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨k, rfl⟩
    have := R418.passageTime_tri ω x z (ρ k)
    linarith
  exact tendsto_nhds_unique hlim (tendsto_atTop_ciInf (antitone_excessSeq hρ z) hbdd)

theorem rayExcess_nonneg {ω : Config} {x z : ℤ × ℤ} {ρ : ℕ → ℤ × ℤ} (hρ : ρ ∈ rays ω x) :
    0 ≤ rayExcess ω x z ρ := by
  rw [rayExcess_eq_iInf hρ]
  refine le_ciInf fun k => ?_
  have := R418.passageTime_tri ω x z (ρ k)
  linarith

theorem rayExcess_mono_along_ray {ω : Config} {x : ℤ × ℤ} {ρ g : ℕ → ℤ × ℤ} (hg : g ∈ rays ω x)
    (hρ : ρ ∈ rays ω x) : Monotone fun m : ℕ => rayExcess ω x (g m) ρ := by
  refine monotone_nat_of_le_succ fun m => ?_
  rw [rayExcess_eq_iInf hρ, rayExcess_eq_iInf hρ]
  have hbdd : BddBelow (Set.range fun k => (passageTime ω x (g m) : ℝ) +
      passageTime ω (g m) (ρ k) - passageTime ω x (ρ k)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨k, rfl⟩
    have := R418.passageTime_tri ω x (g m) (ρ k)
    linarith
  refine le_ciInf fun k => ?_
  refine (ciInf_le hbdd k).trans ?_
  have h1 := R418.passageTime_ray_add hg (Nat.zero_le m) (Nat.le_succ m)
  rw [hg.1] at h1
  have h2 := R418.passageTime_tri ω (g m) (g (m + 1)) (ρ k)
  linarith

theorem iSup_iInf_eq_iInf_iSup_of_compact {X : Type*} [TopologicalSpace X] [T2Space X] {C : Set X}
    (hC : IsCompact C) {g : ℕ → X → ℝ≥0∞} (hg : ∀ k, ∀ y ∈ C, g (k + 1) y ≤ g k y)
    (hcl : ∀ k (r : ℝ≥0∞), IsClosed {y | r ≤ g k y}) :
    ⨆ y ∈ C, ⨅ k, g k y = ⨅ k, ⨆ y ∈ C, g k y := by
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun y hy => le_iInf fun k => ?_
    exact le_iSup₂_of_le y hy (iInf_le _ k)
  · refine le_of_forall_lt fun r hr => ?_
    obtain ⟨r', hrr', hr'⟩ := exists_between hr
    let t : ℕ → Set X := fun k => C ∩ {y | r' ≤ g k y}
    have htd : ∀ k, t (k + 1) ⊆ t k := fun k y hy => ⟨hy.1, (le_trans hy.2 (hg k y hy.1))⟩
    have htn : ∀ k, (t k).Nonempty := by
      intro k
      have := lt_of_lt_of_le hr' (iInf_le _ k)
      obtain ⟨y, hy, hyr⟩ := by simpa only [lt_iSup_iff, exists_prop] using this
      exact ⟨y, hy, hyr.le⟩
    have ht0 : IsCompact (t 0) := hC.inter_right (hcl 0 r')
    obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed t htd htn
      ht0 (fun k => hC.isClosed.inter (hcl k r'))
    have hyC : y ∈ C := (mem_iInter.1 hy 0).1
    exact lt_of_lt_of_le hrr' (le_iSup₂_of_le y hyC (le_iInf fun k => (mem_iInter.1 hy k).2))

end AhlbergHoffman.A2.PartE
