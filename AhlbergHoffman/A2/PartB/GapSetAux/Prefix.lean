/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core

/-!
# Prefix convergence facts for the gap set arguments
-/

@[expose] public section

open Filter
open scoped Topology

namespace AhlbergHoffman.A2.PartB

/-- Convergence of rays in the product topology gives eventual agreement on every fixed finite prefix. -/
theorem eventually_agreeUpTo_of_tendsto {gs : ℕ → ℕ → ℤ × ℤ} {g : ℕ → ℤ × ℤ} {m : ℕ}
    (hgs : Tendsto gs atTop (𝓝 g)) : ∀ᶠ n in atTop, AgreeUpTo (gs n) g m := by
  have hcoord : ∀ i, ∀ᶠ n in atTop, gs n i = g i := by
    intro i
    have hi := (tendsto_pi_nhds.mp hgs) i
    have hs : ({g i} : Set (ℤ × ℤ)) ∈ 𝓝 (g i) :=
      (isOpen_discrete ({g i} : Set (ℤ × ℤ))).mem_nhds (Set.mem_singleton _)
    filter_upwards [hi hs] with n hn
    exact Set.mem_singleton_iff.mp hn
  induction m with
  | zero =>
      filter_upwards [hcoord 0] with n hn
      intro i hi
      have h : i = 0 := by omega
      simpa [h] using hn
  | succ m ih =>
      filter_upwards [ih, hcoord (m + 1)] with n hn hlast
      intro i hi
      by_cases hle : i ≤ m
      · exact hn i hle
      · have h : i = m + 1 := by omega
        simpa [h] using hlast

end AhlbergHoffman.A2.PartB
