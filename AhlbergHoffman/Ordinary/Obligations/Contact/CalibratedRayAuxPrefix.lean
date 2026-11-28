/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.Ordinary.Core.Terminal
public import AhlbergHoffman.Ordinary.Core.Excess
import AhlbergHoffman.R418.Trap.Compact

/-!
# Calibrated rays: the prefix limit of simple geodesics

Source: Part I, Section 8 ("take a prefix limit `p` of geodesics to a sequence
realizing `P_s`"; "the equality on the finite paths passes to `P_s(x, p_i) = T(x, p_i)`").

* `CalibratedRayAux.passageTime_eq_add_getVert`: a geodesic walk splits the passage time at each of its vertices;
* `CalibratedRayAux.exists_ray_frequently_agree`: finite branching (compactness of the rooted path space) turns
  simple geodesics to sites tending to infinity into an injective ray with all prefixes retained;
* `CalibratedRayAux.calibration_of_frequently_agree`: the splitting passes to the limit of the differences, so a
  prefix-limit ray is calibrated by the limit `P`;
* `CalibratedRayAux.passExcess_eq_zero_of_getVert_eq`: a geodesic walk through `g i` has no excess there.
-/

public section

open Filter Set Topology
open scoped NNReal

namespace AhlbergHoffman.Ordinary.CalibratedRayAux

variable {ω : Config}

/-- A geodesic walk splits the passage time at each of its vertices. -/
theorem passageTime_eq_add_getVert {u v : ℤ × ℤ} {p : grid.Walk u v} (hp : IsGeodesic ω p) (n : ℕ) :
    (passageTime ω u v : ℝ) = passageTime ω u (p.getVert n) + passageTime ω (p.getVert n) v := by
  have h1 := R418.Trap.isGeodesic_take hp n
  have h2 := R418.Trap.isGeodesic_drop hp n
  have h3 := R418.Trap.walkCost_take_add_drop ω p n
  unfold IsGeodesic at h1 h2 hp
  rw [h1, h2, hp] at h3
  exact_mod_cast h3.symm

/-- **Prefix limit of simple geodesics.** If `p n` are geodesic paths from `x` to sites `z n` tending to infinity,
there is an injective ray `g` from `x` such that for every `k` the first `k` steps of `p n` agree with those of `g`
for infinitely many `n`. -/
theorem exists_ray_frequently_agree {x : ℤ × ℤ} {z : ℕ → ℤ × ℤ} (hz : Tendsto z atTop cofinite)
    (p : ∀ n, grid.Walk x (z n)) (hpath : ∀ n, (p n).IsPath) (hgeo : ∀ n, IsGeodesic ω (p n)) :
    ∃ g ∈ rays ω x, Function.Injective g ∧ ∀ k : ℕ, ∃ᶠ n in atTop, ∀ j ≤ k, (p n).getVert j = g j := by
  obtain ⟨g, -, hc⟩ := (R418.Trap.isCompact_pathBox x).exists_mapClusterPt (f := (atTop : Filter ℕ))
    (u := fun n => (p n).getVert)
    (by
      rw [le_principal_iff]
      exact mem_map.2 (Eventually.of_forall fun n => R418.Trap.getVert_mem_pathBox (p n)))
  have hfreq : ∀ k : ℕ, ∃ᶠ n in atTop, ∀ j ≤ k, (p n).getVert j = g j :=
    fun k => R418.Trap.frequently_agree_of_mapClusterPt hc k
  have hrays : g ∈ rays ω x := by
    refine R418.Trap.mem_rays_of_approx fun k => ?_
    obtain ⟨n, hn, hl⟩ := ((hfreq k).and_eventually (R418.Trap.eventually_le_length hz p k)).exists
    exact ⟨z n, p n, hgeo n, hl, hn⟩
  refine ⟨g, hrays, ?_, hfreq⟩
  intro i j hij
  obtain ⟨n, hn, hl⟩ :=
    ((hfreq (max i j)).and_eventually (R418.Trap.eventually_le_length hz p (max i j))).exists
  exact (hpath n).getVert_injOn (le_trans (le_max_left _ _) hl) (le_trans (le_max_right _ _) hl)
    ((hn i (le_max_left _ _)).trans (hij.trans (hn j (le_max_right _ _)).symm))

/-- **Calibration.** If geodesic walks `p n` from `x` to the terminals `z n` follow `g` for `i` steps infinitely often,
and `P` is the limit of the differences `Δ_{z n}`, then `P(x, g i) = T(x, g i)`. -/
theorem calibration_of_frequently_agree {x : ℤ × ℤ} {z : ℕ → ℤ × ℤ} (p : ∀ n, grid.Walk x (z n))
    (hgeo : ∀ n, IsGeodesic ω (p n)) {g : ℕ → ℤ × ℤ} {Pl : ℤ × ℤ → ℤ × ℤ → ℝ}
    (hΔ : ∀ a b, Tendsto (fun n => (passageTime ω a (z n) : ℝ) - passageTime ω b (z n)) atTop (𝓝 (Pl a b)))
    (hfreq : ∀ k : ℕ, ∃ᶠ n in atTop, ∀ j ≤ k, (p n).getVert j = g j) (i : ℕ) :
    Pl x (g i) = passageTime ω x (g i) := by
  refine tendsto_nhds_unique_of_frequently_eq (hΔ x (g i))
    (tendsto_const_nhds (x := (passageTime ω x (g i) : ℝ))) ?_
  refine (hfreq i).mono fun n hn => ?_
  have h := passageTime_eq_add_getVert (hgeo n) i
  rw [hn i le_rfl] at h
  linarith

/-- A geodesic walk from `b` to `z` through `g i` has zero excess of passage at `g i`. -/
theorem passExcess_eq_zero_of_getVert_eq {b z : ℤ × ℤ} {q : grid.Walk b z} (hq : IsGeodesic ω q)
    {g : ℕ → ℤ × ℤ} {i : ℕ} (h : q.getVert i = g i) : passExcess ω (g i) b z = 0 := by
  have h1 := passageTime_eq_add_getVert hq i
  rw [h] at h1
  unfold passExcess
  linarith

end AhlbergHoffman.Ordinary.CalibratedRayAux
