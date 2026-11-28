/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.TransferAux.Extremum
public import AhlbergHoffman.A2.PartD.Core.Paths

/-!
# Lowering a far edge of a geodesic ray does not enlarge a prefix cylinder

This is item (3) of the proof of the divergence of the excess.
Let `g` be a ray of the metric configuration `ω` from `x` which traverses the edge `e` at index `i`, let
`ω' = ω^{e → s}` with `s ≤ ω e` be metric as well, and let `P₁` be a finite path from `x` of length
`m₀ ≤ i` different from `g[0, m₀]`.

* `cyl_update_subset_of_far_edge`: every ray of `ω'` starting with `P₁` is a ray of `ω` starting with `P₁`
  (so `Cyl_x(P₁; ω') ⊆ Cyl_x(P₁; ω)`), and the passage times `T(x, ρ_k)` of `ω'` and `ω` along it agree.

The argument: a ray `ρ` of `ω'` that traverses `e` agrees with `g` up to the index `i + 1`
(`PartB.Transfer.agreeUpTo_of_update_uses_edge`, uniqueness of geodesics in the metric configuration `ω'`), so
`P₁ = ρ[0, m₀] = g[0, m₀]`, a contradiction. Hence `ρ` avoids `e`; then the segments `ρ[0, k]` are geodesics
of both configurations and their costs coincide.
-/

@[expose] public section

open scoped NNReal

namespace AhlbergHoffman.A2.PartE

open AhlbergHoffman.A2.PartD

/-- A walk whose vertices agree with those of a ray that never traverses `e` does not contain `e`. -/
private theorem cylLowering_not_mem_edges_of_avoids {u z : ℤ × ℤ} (p : grid.Walk u z)
    {ρ : ℕ → ℤ × ℤ} {e : Edge} (hagree : ∀ i ≤ p.length, p.getVert i = ρ i)
    (havoid : ∀ l, s(ρ l, ρ (l + 1)) ≠ (e : Sym2 (ℤ × ℤ))) : (e : Sym2 (ℤ × ℤ)) ∉ p.edges := by
  intro hmem
  rw [SimpleGraph.Walk.edges, List.mem_map] at hmem
  obtain ⟨d, hd, hde⟩ := hmem
  obtain ⟨i, hi, hdi⟩ := List.mem_iff_getElem.1 hd
  have hi' : i < p.length := by rwa [SimpleGraph.Walk.length_darts] at hi
  apply havoid i
  rw [← hagree i hi'.le, ← hagree (i + 1) hi', ← hde, ← hdi,
    SimpleGraph.Walk.darts_getElem_eq_getVert]
  rfl

/-- If a ray of the lowered configuration never traverses the lowered edge, then the passage times from
the root along it are the same in both configurations. -/
private theorem cylLowering_passageTime_eq_of_avoids {ω : Config} {e : Edge} {s : ℝ≥0}
    (hs : s ≤ ω e) {x : ℤ × ℤ} {ρ : ℕ → ℤ × ℤ} (hρ : ρ ∈ rays (Function.update ω e s) x)
    (havoid : ∀ l, s(ρ l, ρ (l + 1)) ≠ (e : Sym2 (ℤ × ℤ))) (k : ℕ) :
    passageTime (Function.update ω e s) x (ρ k) = passageTime ω x (ρ k) := by
  obtain ⟨p, hp, hlen, hagree⟩ := R418.Trap.exists_walk_of_ray hρ k
  have hnot := cylLowering_not_mem_edges_of_avoids p (fun i hi => hagree i (hlen ▸ hi)) havoid
  have hgeo : IsGeodesic ω p :=
    PartB.Transfer.isGeodesic_of_update_of_not_mem_edges hs hp hnot
  have h1 : passageTime (Function.update ω e s) x (ρ k) = walkCost (Function.update ω e s) p := hp.symm
  have h2 : passageTime ω x (ρ k) = walkCost ω p := hgeo.symm
  rw [h1, h2, PartB.Transfer.walkCost_update_eq_of_not_mem_edges p hnot]

/-- **Rays of the lowered configuration off `g`.** Let `g` be a ray of the metric configuration `ω` from `x`
traversing the edge `e` at index `i`, and let `ω' = ω^{e → s}` (`s ≤ ω e`) be metric. If `P₁` has length at
most `i` and differs from `g[0, |P₁|]`, then every ray of `ω'` from `x` starting with `P₁` is a ray of `ω`
starting with `P₁`, and its passage times `T(x, ρ_k)` are the same in `ω'` and `ω`. -/
theorem cyl_update_subset_of_far_edge {ω : Config} {e : Edge} {s : ℝ≥0} (hω : IsMetricConfig ω)
    (hω' : IsMetricConfig (Function.update ω e s)) (hs : s ≤ ω e) {x : ℤ × ℤ} {g : ℕ → ℤ × ℤ}
    (hg : g ∈ rays ω x) {i : ℕ} (hi : s(g i, g (i + 1)) = (e : Sym2 (ℤ × ℤ)))
    {P₁ : List (ℤ × ℤ)} (hle : P₁.length ≤ i) (hne : pathPrefix g P₁.length ≠ P₁) :
    ∀ ρ ∈ cyl (Function.update ω e s) x P₁, ρ ∈ cyl ω x P₁ ∧
      ∀ k, passageTime (Function.update ω e s) x (ρ k) = passageTime ω x (ρ k) := by
  intro ρ hρ
  obtain ⟨hρ', hP⟩ := hρ
  by_cases huse : ∃ l, s(ρ l, ρ (l + 1)) = (e : Sym2 (ℤ × ℤ))
  · exfalso
    have hag := PartB.Transfer.agreeUpTo_of_update_uses_edge hω hs hω' hg hρ' hi huse
    refine hne (List.ext_getElem (by simp) fun j hj1 hj2 => ?_)
    rw [getElem_pathPrefix, ← hP j hj2]
    exact (hag (j + 1) (by omega)).symm
  · have havoid : ∀ l, s(ρ l, ρ (l + 1)) ≠ (e : Sym2 (ℤ × ℤ)) := fun l hl => huse ⟨l, hl⟩
    exact ⟨⟨PartB.Transfer.mem_rays_of_update_avoids hs hρ' havoid, hP⟩,
      cylLowering_passageTime_eq_of_avoids hs hρ' havoid⟩

end AhlbergHoffman.A2.PartE
