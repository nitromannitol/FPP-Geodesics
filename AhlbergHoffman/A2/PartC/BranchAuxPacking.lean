/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.BranchAuxCounting
public import AhlbergHoffman.A2.PartC.Defs

/-!
# Disjoint geodesic rays from a finite set of branch vertices

Apply the rooted-forest counting argument to two geodesic rays leaving each
marked vertex in distinct directions of increasing depth. No assumption on
the edge weights is needed: injectivity is supplied explicitly by the premise.
-/

@[expose] public section

namespace AhlbergHoffman.A2.PartC.Branch

open SimpleGraph Set

/-- A finite set of degree-three vertices in a forest in which each edge starts
a simple geodesic ray admits at least half as many disjoint geodesic rays rooted
in that set. -/
theorem exists_ray_family {ω : Config} (H : SimpleGraph (ℤ × ℤ)) (hf : H.IsAcyclic)
    (hray : ∀ x y, H.Adj x y →
      ∃ g ∈ rays ω x, Function.Injective g ∧ g 1 = y ∧ ∀ k, H.Adj (g k) (g (k + 1)))
    (S : Finset (ℤ × ℤ)) (hS : ∀ x ∈ S, 3 ≤ (H.neighborSet x).ncard) :
    ∃ (k : ℕ) (g : Fin k → ℕ → ℤ × ℤ), S.card ≤ 2 * k ∧
      (∀ i, g i ∈ rays ω (g i 0) ∧ Function.Injective (g i) ∧ g i 0 ∈ S) ∧
      Pairwise (fun i j => Disjoint (range (g i)) (range (g j))) := by
  classical
  have hex (x : S) : ∃ g : Fin 2 → ℕ → ℤ × ℤ,
      (∀ i, g i ∈ rays ω x ∧ Function.Injective (g i) ∧
        (∀ k, H.Adj (g i k) (g i (k + 1))) ∧
        (∀ k, depth H (g i (k + 1)) = depth H (g i k) + 1)) ∧
      Function.Injective (fun i => g i 1) := by
    obtain ⟨y, z, hxy, hxz, hyz, hdy, hdz⟩ :=
      exists_two_upper_neighbors hf x (hS x x.property)
    obtain ⟨gy, hgy, hgyi, hgy1, hgya⟩ := hray x y hxy
    obtain ⟨gz, hgz, hgzi, hgz1, hgza⟩ := hray x z hxz
    have hdgy := ray_depth_succ hf hgyi hgya
      (show depth H (gy 1) = depth H (gy 0) + 1 by rw [hgy1, hgy.1]; exact hdy)
    have hdgz := ray_depth_succ hf hgzi hgza
      (show depth H (gz 1) = depth H (gz 0) + 1 by rw [hgz1, hgz.1]; exact hdz)
    let g : Fin 2 → ℕ → ℤ × ℤ := ![gy, gz]
    refine ⟨g, ?_, ?_⟩
    · intro i
      fin_cases i
      · exact ⟨hgy, hgyi, hgya, hdgy⟩
      · exact ⟨hgz, hgzi, hgza, hdgz⟩
    · intro i j he
      fin_cases i <;> fin_cases j
      · rfl
      · change gy 1 = gz 1 at he
        exact (hyz (hgy1.symm.trans (he.trans hgz1))).elim
      · change gz 1 = gy 1 at he
        exact (hyz (hgy1.symm.trans (he.symm.trans hgz1))).elim
      · rfl
  let g (x : S) : Fin 2 → ℕ → ℤ × ℤ := Classical.choose (hex x)
  have hg (x : S) := Classical.choose_spec (hex x)
  obtain ⟨T, pick, hcard, hdisj⟩ := exists_disjoint_family hf
    (fun x : S => (x : ℤ × ℤ)) Subtype.val_injective g
    (fun x i => (hg x).1 i |>.1.1)
    (fun x i => (hg x).1 i |>.2.2.1)
    (fun x i => (hg x).1 i |>.2.2.2) (fun x => (hg x).2)
  let e : Fin T.card ≃ T := T.equivFin.symm
  let f (i : Fin T.card) := g (e i) (pick (e i))
  refine ⟨T.card, f, ?_, ?_, ?_⟩
  · simpa only [Fintype.card_coe] using hcard
  · intro i
    have hi := (hg (e i)).1 (pick (e i))
    have hroot : f i 0 = ((e i).val : ℤ × ℤ) := hi.1.1
    exact ⟨hroot ▸ hi.1, hi.2.1, hroot ▸ (e i).val.property⟩
  · intro i j hij
    exact hdisj (fun he => hij (e.injective he))

end AhlbergHoffman.A2.PartC.Branch
