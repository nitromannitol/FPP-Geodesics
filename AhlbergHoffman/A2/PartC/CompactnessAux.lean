/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.Defs
public import AhlbergHoffman.R418.Trap.Walk

/-!
# Compactness of two-sided geodesics

Coordinate bounds for bi-infinite nearest-neighbour paths give a compact product in which a
sequence of bigeodesics through a fixed vertex has a pointwise convergent subsequence. The
finite-geodesic limit lemma then shows that every integer shift of the limit is a ray.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartC

/-- The coordinatewise box of two-sided paths at bounded graph distance from `x`. -/
def biPathBox (x : ℤ × ℤ) : Set (ℤ → ℤ × ℤ) :=
  Set.pi univ fun k : ℤ =>
    {y : ℤ × ℤ | |y.1 - x.1| ≤ (k.natAbs : ℤ) ∧ |y.2 - x.2| ≤ (k.natAbs : ℤ)}

theorem isCompact_biPathBox (x : ℤ × ℤ) : IsCompact (biPathBox x) := by
  unfold biPathBox
  refine isCompact_univ_pi fun k => ?_
  have hbox : {y : ℤ × ℤ | |y.1 - x.1| ≤ (k.natAbs : ℤ) ∧
      |y.2 - x.2| ≤ (k.natAbs : ℤ)} =
      Set.Icc (x.1 - (k.natAbs : ℤ)) (x.1 + (k.natAbs : ℤ)) ×ˢ
        Set.Icc (x.2 - (k.natAbs : ℤ)) (x.2 + (k.natAbs : ℤ)) := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Icc, abs_le]
    omega
  rw [hbox]
  exact ((Set.finite_Icc _ _).prod (Set.finite_Icc _ _)).isCompact

theorem mem_biPathBox_of_isBigeodesic {ω : Config} {x : ℤ × ℤ} {L : ℤ → ℤ × ℤ}
    (h0 : L 0 = x) (hL : IsBigeodesic ω L) : L ∈ biPathBox x := by
  have hadj (k : ℤ) : grid.Adj (L k) (L (k + 1)) := by
    obtain ⟨hadj, -⟩ := hL k
    simpa using hadj 0
  have hpos : (fun n : ℕ => L (n : ℤ)) ∈ R418.Trap.pathBox x := by
    apply R418.Trap.mem_pathBox h0
    intro n
    exact Or.inr (by simpa using hadj (n : ℤ))
  have hneg : (fun n : ℕ => L (-(n : ℤ))) ∈ R418.Trap.pathBox x := by
    apply R418.Trap.mem_pathBox h0
    intro n
    apply Or.inr
    have hidx : -(n : ℤ) = -((n + 1 : ℕ) : ℤ) + 1 := by push_cast; omega
    rw [hidx]
    exact (hadj (-((n + 1 : ℕ) : ℤ))).symm
  intro k _
  cases k with
  | ofNat n =>
      simpa [R418.Trap.pathBox] using hpos n (mem_univ n)
  | negSucc n =>
      have hk : Int.negSucc n = -((n + 1 : ℕ) : ℤ) := by omega
      have hr : (Int.negSucc n).natAbs = n + 1 := by simp
      change |(L (Int.negSucc n)).1 - x.1| ≤ (Int.negSucc n).natAbs ∧
        |(L (Int.negSucc n)).2 - x.2| ≤ (Int.negSucc n).natAbs
      rw [hr, hk]
      have hh := hneg (n + 1) (mem_univ (n + 1))
      simpa [R418.Trap.pathBox] using hh

/-- A pointwise limit of bigeodesics through a fixed vertex is again a bigeodesic. -/
theorem exists_tendsto_subseq_isBigeodesic {ω : Config} {x : ℤ × ℤ}
    (L : ℕ → ℤ → ℤ × ℤ) (h0 : ∀ n, L n 0 = x)
    (hL : ∀ n, IsBigeodesic ω (L n)) :
    ∃ Llim : ℤ → ℤ × ℤ, IsBigeodesic ω Llim ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun n => L (φ n)) atTop (𝓝 Llim) := by
  have hbox : ∀ n, L n ∈ biPathBox x := fun n => mem_biPathBox_of_isBigeodesic (h0 n) (hL n)
  obtain ⟨Llim, -, φ, hφ, hconv⟩ :=
    (isCompact_biPathBox x).tendsto_subseq (x := fun n => L n) hbox
  have hcoord (k : ℤ) : ∀ᶠ n in atTop, L (φ n) k = Llim k := by
    have heval : Tendsto (fun f : ℤ → ℤ × ℤ => f k) (𝓝 Llim) (𝓝 (Llim k)) :=
      (continuous_apply k).tendsto Llim
    have h := heval.comp hconv
    exact h.eventually
      ((isOpen_discrete ({Llim k} : Set (ℤ × ℤ))).mem_nhds rfl)
  have hshift : ∀ i : ℤ, IsRay ω (fun k : ℕ => Llim (i + k)) := by
    intro i
    have hr : (fun k : ℕ => Llim (i + k)) ∈ rays ω (Llim i) := by
      apply R418.Trap.mem_rays_of_approx (ω := ω)
      intro k
      have hevent : ∀ᶠ n in atTop, ∀ j ≤ k, L (φ n) (i + j) = Llim (i + j) := by
        induction k with
        | zero =>
            filter_upwards [hcoord i] with n hn j hj
            have : j = 0 := by omega
            subst j
            simpa using hn
        | succ k ih =>
            filter_upwards [ih, hcoord (i + (k + 1 : ℕ))] with n hprev hlast j hj
            rcases lt_or_eq_of_le hj with hj | rfl
            · exact hprev j (by omega)
            · exact hlast
      obtain ⟨n, hn⟩ := hevent.exists
      obtain ⟨hadj, hgeo⟩ := hL (φ n) i
      obtain ⟨p, hp, hplen, hpvert⟩ := R418.Trap.exists_walk_of_ray ⟨rfl, hadj, hgeo⟩ k
      have hstart : L (φ n) (i + (0 : ℤ)) = Llim i := by simpa using hn 0 (by omega)
      have hend : L (φ n) (i + k) = Llim (i + k) := by simpa using hn k le_rfl
      refine ⟨Llim (i + k), p.copy hstart hend, ?_, ?_, ?_⟩
      · unfold IsGeodesic
        rw [Glue.walkCost_copy, hp]
        congr 1
      · simp [SimpleGraph.Walk.length_copy, hplen]
      · intro j hj
        rw [SimpleGraph.Walk.getVert_copy, hpvert j hj, hn j hj]
    exact hr.2
  refine ⟨Llim, ?_, φ, hφ, hconv⟩
  change ∀ i : ℤ, IsRay ω (fun k : ℕ => Llim (i + k))
  exact hshift

end AhlbergHoffman.A2.PartC
