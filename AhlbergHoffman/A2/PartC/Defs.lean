/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.Infra.RayGlue
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Data.Set.Function
public import Mathlib.Data.Int.Interval

/-!
# Definitions: bigeodesic arms and the disjoint-ray packing number

`𝓑_x(ω)` is the set of geodesic rays from `x` that occur as the forward arm `L[x, ∞)` of some
bigeodesic `L` through `x`. `K_n^ray(ω)` is the maximum number of pairwise vertex-disjoint
geodesic rays with roots in `K_n`.

Geodesic rays and bigeodesics are meant to be simple paths. The reused predicates `rays`/`IsRay`
and `IsBigeodesic` ask only for nearest-neighbour steps and minimizing finite segments. Positive
weights make such paths simple, but zero weights do not (a path may then bounce on an edge).
So both definitions state simplicity (injectivity) in their bodies, and they are correct for
every configuration `ω`:

* `bigeodesicArms ω x`: the paths `g` from `x` that are the forward arm (`L k = g k`, `k ≥ 0`) of a simple
  bigeodesic `L` through `x = L 0`; each is a simple geodesic ray from `x` (`mem_rays_of_mem_bigeodesicArms`).
  A bigeodesic and its reversal are both bigeodesics, so either arm counts.
* `rayPacking ω n`: the largest `k` such that `k` pairwise vertex-disjoint simple geodesic rays have their roots
  in `K_n = [-n, n]²`. Disjoint rays have distinct roots, so `k ≤ (2n + 1)²` (`le_sq_of_pairwise_disjoint`);
  the supremum is a maximum (`exists_rayPacking`, `le_rayPacking`).

On the metric event (positive weights) the simplicity clauses are automatic, and the definitions agree with the
same formulas without them (`bigeodesicArms_eq_of_isMetricConfig`, `rayPacking_eq_of_isMetricConfig`).
-/

@[expose] public section

open Set

namespace AhlbergHoffman.A2.PartC

/-- `𝓑_x(ω)`: the paths from `x` that are the forward arm of a simple bigeodesic through
`x` (bigeodesics are simple two-sided paths whose finite segments minimize passage time). -/
def bigeodesicArms (ω : Config) (x : ℤ × ℤ) : Set (ℕ → ℤ × ℤ) :=
  {g | g 0 = x ∧ ∃ L : ℤ → ℤ × ℤ, Function.Injective L ∧ IsBigeodesic ω L ∧ ∀ k : ℕ, L k = g k}

/-- `K_n^ray(ω)`: the maximum number of pairwise vertex-disjoint simple geodesic rays
with roots in `K_n`. -/
noncomputable def rayPacking (ω : Config) (n : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ g : Fin k → ℕ → ℤ × ℤ,
    (∀ i, g i ∈ rays ω (g i 0) ∧ Function.Injective (g i) ∧ max |(g i 0).1| |(g i 0).2| ≤ (n : ℤ)) ∧
      Pairwise fun i j => Disjoint (range (g i)) (range (g j))}

/-- Every bigeodesic arm is a simple geodesic ray from `x`. -/
theorem mem_rays_of_mem_bigeodesicArms {ω : Config} {x : ℤ × ℤ} {g : ℕ → ℤ × ℤ}
    (h : g ∈ bigeodesicArms ω x) : g ∈ rays ω x ∧ Function.Injective g := by
  obtain ⟨h0, L, hLi, hL, hLg⟩ := h
  have e : (fun k : ℕ => L (0 + k)) = g := funext fun k => by simp [hLg]
  refine ⟨⟨h0, e ▸ hL 0⟩, fun a b hab => ?_⟩
  have := hLi (show L a = L b by rw [hLg, hLg, hab])
  exact_mod_cast this

/-- On the metric event every bigeodesic is simple, so `𝓑_x(ω)` is the set of forward arms of bigeodesics
through `x` in the sense of the reused predicate `IsBigeodesic`. -/
theorem bigeodesicArms_eq_of_isMetricConfig {ω : Config} (hω : IsMetricConfig ω) (x : ℤ × ℤ) :
    bigeodesicArms ω x = {g | g 0 = x ∧ ∃ L : ℤ → ℤ × ℤ, IsBigeodesic ω L ∧ ∀ k : ℕ, L k = g k} := by
  ext g
  constructor
  · rintro ⟨h0, L, -, hL, hLg⟩
    exact ⟨h0, L, hL, hLg⟩
  · rintro ⟨h0, L, hL, hLg⟩
    exact ⟨h0, L, (Glue.isLine_planar hω.1 hL).injective, hL, hLg⟩

/-- Paths with pairwise disjoint vertex sets and roots in `K_n` are at most `(2n + 1)²` many (their roots are
distinct points of `K_n`). -/
theorem le_sq_of_pairwise_disjoint {n k : ℕ} (g : Fin k → ℕ → ℤ × ℤ)
    (hg : ∀ i, max |(g i 0).1| |(g i 0).2| ≤ (n : ℤ))
    (hd : Pairwise fun i j => Disjoint (range (g i)) (range (g j))) : k ≤ (2 * n + 1) ^ 2 := by
  classical
  have hmaps : ∀ i ∈ (Finset.univ : Finset (Fin k)),
      g i 0 ∈ Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n := by
    intro i _
    have h1 : |(g i 0).1| ≤ n := le_trans (le_max_left _ _) (hg i)
    have h2 : |(g i 0).2| ≤ n := le_trans (le_max_right _ _) (hg i)
    rw [abs_le] at h1 h2
    simp only [Finset.mem_product, Finset.mem_Icc]
    exact ⟨h1, h2⟩
  have hinj : Set.InjOn (fun i => g i 0) (Finset.univ : Finset (Fin k)) := by
    intro i _ j _ hij
    by_contra hne
    exact Set.disjoint_left.1 (hd hne) ⟨0, rfl⟩ ⟨0, (show g i 0 = g j 0 from hij).symm⟩
  have hc := Finset.card_le_card_of_injOn (fun i => g i 0) hmaps hinj
  rw [Finset.card_univ, Fintype.card_fin, Finset.card_product, Int.card_Icc] at hc
  have e : (n + 1 - -(n : ℤ)).toNat = 2 * n + 1 := by omega
  rw [e] at hc
  simpa [sq] using hc

/-- The supremum defining `K_n^ray(ω)` is attained: there are `K_n^ray(ω)` pairwise vertex-disjoint simple
geodesic rays with roots in `K_n`. -/
theorem exists_rayPacking (ω : Config) (n : ℕ) :
    ∃ g : Fin (rayPacking ω n) → ℕ → ℤ × ℤ,
      (∀ i, g i ∈ rays ω (g i 0) ∧ Function.Injective (g i) ∧ max |(g i 0).1| |(g i 0).2| ≤ (n : ℤ)) ∧
        Pairwise fun i j => Disjoint (range (g i)) (range (g j)) := by
  have h : rayPacking ω n ∈ {k : ℕ | ∃ g : Fin k → ℕ → ℤ × ℤ,
      (∀ i, g i ∈ rays ω (g i 0) ∧ Function.Injective (g i) ∧ max |(g i 0).1| |(g i 0).2| ≤ (n : ℤ)) ∧
        Pairwise fun i j => Disjoint (range (g i)) (range (g j))} := by
    refine Nat.sSup_mem ⟨0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩ ⟨(2 * n + 1) ^ 2, ?_⟩
    rintro k ⟨g, hg, hd⟩
    exact le_sq_of_pairwise_disjoint g (fun i => (hg i).2.2) hd
  exact h

/-- `K_n^ray(ω)` bounds the size of every packing of pairwise vertex-disjoint simple geodesic rays with roots in
`K_n`. -/
theorem le_rayPacking {ω : Config} {n k : ℕ} (g : Fin k → ℕ → ℤ × ℤ)
    (hg : ∀ i, g i ∈ rays ω (g i 0) ∧ Function.Injective (g i) ∧ max |(g i 0).1| |(g i 0).2| ≤ (n : ℤ))
    (hd : Pairwise fun i j => Disjoint (range (g i)) (range (g j))) : k ≤ rayPacking ω n := by
  refine le_csSup ⟨(2 * n + 1) ^ 2, ?_⟩ ⟨g, hg, hd⟩
  rintro k ⟨g, hg, hd⟩
  exact le_sq_of_pairwise_disjoint g (fun i => (hg i).2.2) hd

/-- On the metric event every ray is simple, so `K_n^ray(ω)` is the same supremum without the simplicity
clause, over the reused `rays`. -/
theorem rayPacking_eq_of_isMetricConfig {ω : Config} (hω : IsMetricConfig ω) (n : ℕ) :
    rayPacking ω n = sSup {k : ℕ | ∃ g : Fin k → ℕ → ℤ × ℤ,
      (∀ i, g i ∈ rays ω (g i 0) ∧ max |(g i 0).1| |(g i 0).2| ≤ (n : ℤ)) ∧
        Pairwise fun i j => Disjoint (range (g i)) (range (g j))} := by
  unfold rayPacking
  congr 1
  ext k
  constructor
  · rintro ⟨g, hg, hd⟩
    exact ⟨g, fun i => ⟨(hg i).1, (hg i).2.2⟩, hd⟩
  · rintro ⟨g, hg, hd⟩
    exact ⟨g, fun i => ⟨(hg i).1, (Glue.isRay_planar hω.1 (hg i).1.2).injective, (hg i).2⟩, hd⟩

end AhlbergHoffman.A2.PartC
