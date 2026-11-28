/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Core
public import AhlbergHoffman.R418.Sector.Bigeodesic
public import AhlbergHoffman.R418.Rayb.Cocycle

/-!
# Helper for P1-19: no bigeodesic upper arm is linear to a canonical-tree functional

On a configuration where the canonical family `G` of `ρ` has uniqueness and finite ancestry, an injective
bigeodesic whose upper arm has Busemann function linear to `ρ` gives infinitely many ancestors of `g 0`.
The lower arm is the upper arm of the reversed bigeodesic.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace AhlbergHoffman.Bigeo.Part1

open AhlbergHoffman.R418

theorem no_upperArm_linear {ω : Config} {G : ℤ × ℤ → ℕ → ℤ × ℤ} {ρ : Plane →L[ℝ] ℝ}
    (huniq : ∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, BusemannLinearTo ω g ρ → g = G x)
    (hfin : ∀ z : ℤ × ℤ, {x : ℤ × ℤ | ∃ n, G x n = z}.Finite)
    {g : ℤ → ℤ × ℤ} (hinj : Function.Injective g) (hg : IsBigeodesic ω g)
    (hlin : BusemannLinearTo ω (upperArm g) ρ) : False := by
  obtain ⟨B, hB, hA⟩ := hlin
  have hmem : ∀ n : ℕ, (g (-(n : ℤ))) ∈ {x : ℤ × ℤ | ∃ m, G x m = g 0} := by
    intro n
    have hray : (fun k : ℕ => g (-(n : ℤ) + k)) ∈ rays ω (g (-(n : ℤ))) := ⟨by simp, hg _⟩
    have hco : Coalesce (upperArm g) (fun k : ℕ => g (-(n : ℤ) + k)) :=
      ⟨0, n, fun k => by simp only [upperArm]; congr 1; push_cast; ring⟩
    have heq := huniq _ _ hray ⟨B, IsBusemann.of_coalesce hB hco, hA⟩
    refine ⟨n, ?_⟩
    rw [← heq]; simp
  have hinf : (Set.range fun n : ℕ => g (-(n : ℤ))).Infinite :=
    Set.infinite_range_of_injective fun a b h => by
      have := hinj h
      omega
  exact hinf ((hfin (g 0)).subset (by rintro _ ⟨n, rfl⟩; exact hmem n))

end AhlbergHoffman.Bigeo.Part1
