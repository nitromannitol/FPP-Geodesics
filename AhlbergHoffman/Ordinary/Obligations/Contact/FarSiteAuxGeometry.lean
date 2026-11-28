/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Statements.ToPlane
public import AhlbergHoffman.Statements.Grid
public import AhlbergHoffman.Ordinary.Core.Terminal
public import AhlbergHoffman.R418.Basic.Plane

/-!
# A far site on the row (8.0): the pathwise argument

Source: Part I, Section 8 ("for every two sites `a, b` on the same row a site `c`
sufficiently far to their right has both spacings large enough by (8.0)").

On a fixed sample satisfying the confinement statement (8.0) for a set `U` of directions:

* `exists_offset_bound`: at every fixed site `a` the offset is finite (confinement with `A = |a| + 1`, `ε = 1`);
* `eventually_offset_bound_far`: along the row `(n, r)`, the offset at the site `(n, r)` is at most `⌈n / 8⌉`, for
  all large `n` (confinement with `A = 1 + |r|`, `ε = 1/8`, `R = n`);
* `farSite_of_confinement`: for two sites on one row, a far site `c` to the right has twice each of the three offsets
  smaller than both spacings.
-/

@[expose] public section

open Filter Set Topology

namespace AhlbergHoffman.Ordinary.FarSiteAux

/-- **Finite offset at a fixed site** (Part I, Section 8). If confinement (8.0) holds on the sample, then at each site
`a` the vertices of late simple geodesics on or below the row of `a` stay within some natural number `H` of `a`. -/
theorem exists_offset_bound {ω : Config} {U : Set Plane}
    (h : ∀ A ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop, ∀ a : ℤ × ℤ, ‖toPlane a‖ ≤ A * R →
      ∀ᶠ z in toContact U, ∀ p : grid.Walk a z, p.IsPath → IsGeodesic ω p →
        ∀ w ∈ p.support, w.2 ≤ a.2 → ‖toPlane (w - a)‖ ≤ ε * R)
    (a : ℤ × ℤ) :
    ∃ H : ℕ, ∀ᶠ z in toContact U, ∀ p : grid.Walk a z, p.IsPath → IsGeodesic ω p →
      ∀ w ∈ p.support, w.2 ≤ a.2 → ‖toPlane (w - a)‖ ≤ H := by
  obtain ⟨R, hR, hR1⟩ := ((h (‖toPlane a‖ + 1) 1 one_pos).and (eventually_ge_atTop 1)).exists
  refine ⟨⌈R⌉₊, (hR a ?_).mono fun z hz p hp hg w hw hle => ?_⟩
  · nlinarith [norm_nonneg (toPlane a)]
  · refine (hz p hp hg w hw hle).trans ?_
    rw [one_mul]
    exact Nat.le_ceil R

/-- **Offsets along the row are sublinear** (Part I, Section 8). If confinement (8.0) holds on the sample, then for all
large `n` the vertices of late simple geodesics from the site `(n, r)`, on or below the row `r`, stay within
`⌈n / 8⌉` of it; here `⌈n / 8⌉` is written `(n + 7) / 8` in `ℕ`. -/
theorem eventually_offset_bound_far {ω : Config} {U : Set Plane}
    (h : ∀ A ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop, ∀ a : ℤ × ℤ, ‖toPlane a‖ ≤ A * R →
      ∀ᶠ z in toContact U, ∀ p : grid.Walk a z, p.IsPath → IsGeodesic ω p →
        ∀ w ∈ p.support, w.2 ≤ a.2 → ‖toPlane (w - a)‖ ≤ ε * R)
    (r : ℤ) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ z in toContact U, ∀ p : grid.Walk ((n : ℤ), r) z, p.IsPath → IsGeodesic ω p →
      ∀ w ∈ p.support, w.2 ≤ r → ‖toPlane (w - ((n : ℤ), r))‖ ≤ (((n + 7) / 8 : ℕ) : ℝ) := by
  have hR := tendsto_natCast_atTop_atTop (R := ℝ) |>.eventually
    (h (1 + |(r : ℝ)|) (1 / 8) (by norm_num))
  filter_upwards [hR, eventually_ge_atTop 1] with n hn hn1
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hnorm : ‖toPlane ((n : ℤ), r)‖ ≤ (1 + |(r : ℝ)|) * n := by
    refine (R418.norm_toPlane_le_abs_add_abs _).trans ?_
    have : |((n : ℤ) : ℝ)| = n := by simp
    simp only [this]
    nlinarith [abs_nonneg (r : ℝ)]
  refine (hn ((n : ℤ), r) hnorm).mono fun z hz p hp hg w hw hle => ?_
  refine (hz p hp hg w hw hle).trans ?_
  have h8 : n ≤ 8 * ((n + 7) / 8) := by omega
  have h8' : (n : ℝ) ≤ 8 * (((n + 7) / 8 : ℕ) : ℝ) := by exact_mod_cast h8
  linarith

/-- **A far site on the row** (Part I, Section 8), pathwise. If confinement (8.0) holds on the sample, then for any two
sites `a`, `b` (the argument does not use that they share a row) there are a site `c` on the row to the right of both and bounds `Ha`, `Hb`, `Hc` on the
offsets at `a`, `b`, `c` with `2 Ha`, `2 Hb`, `2 Hc` smaller than the relevant spacings. -/
theorem farSite_of_confinement {ω : Config} {U : Set Plane}
    (h : ∀ A ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop, ∀ a : ℤ × ℤ, ‖toPlane a‖ ≤ A * R →
      ∀ᶠ z in toContact U, ∀ p : grid.Walk a z, p.IsPath → IsGeodesic ω p →
        ∀ w ∈ p.support, w.2 ≤ a.2 → ‖toPlane (w - a)‖ ≤ ε * R)
    (a b : ℤ × ℤ) :
    ∃ c : ℤ × ℤ, c.2 = a.2 ∧ a.1 < c.1 ∧ b.1 < c.1 ∧
      ∃ Ha Hb Hc : ℕ, 2 * (Ha : ℤ) < c.1 - a.1 ∧ 2 * (Hc : ℤ) < c.1 - a.1 ∧
        2 * (Hb : ℤ) < c.1 - b.1 ∧ 2 * (Hc : ℤ) < c.1 - b.1 ∧
        (∀ᶠ z in toContact U, ∀ p : grid.Walk a z, p.IsPath → IsGeodesic ω p →
          ∀ w ∈ p.support, w.2 ≤ a.2 → ‖toPlane (w - a)‖ ≤ Ha) ∧
        (∀ᶠ z in toContact U, ∀ p : grid.Walk b z, p.IsPath → IsGeodesic ω p →
          ∀ w ∈ p.support, w.2 ≤ b.2 → ‖toPlane (w - b)‖ ≤ Hb) ∧
        (∀ᶠ z in toContact U, ∀ p : grid.Walk c z, p.IsPath → IsGeodesic ω p →
          ∀ w ∈ p.support, w.2 ≤ c.2 → ‖toPlane (w - c)‖ ≤ Hc) := by
  obtain ⟨Ha, hHa⟩ := exists_offset_bound h a
  obtain ⟨Hb, hHb⟩ := exists_offset_bound h b
  obtain ⟨n, hn, hnN⟩ := ((eventually_offset_bound_far h a.2).and
    (eventually_gt_atTop (4 * a.1.toNat + 4 * b.1.toNat + 2 * Ha + 2 * Hb + 8))).exists
  refine ⟨((n : ℤ), a.2), rfl, ?_, ?_, Ha, Hb, (n + 7) / 8, ?_, ?_, ?_, ?_, hHa, hHb, hn⟩ <;>
    (try dsimp only) <;> omega

end AhlbergHoffman.Ordinary.FarSiteAux
