/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.WedgeAux.EndOrder
public import AhlbergHoffman.A2.PartC.WedgeAux.Sides
public import AhlbergHoffman.A2.PartC.CompactnessAuxFinite
public import AhlbergHoffman.R418.Trap.Walk

/-! # Compact limits and empty wedges -/

@[expose] public section

open Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartC

open AhlbergHoffman.Planar

/-- Long finite geodesics from a fixed root have a subsequence converging on every finite prefix
to a ray from that root. -/
theorem exists_ray_limit_of_long_geodesics {ω : Config} {x : ℤ × ℤ}
    (y : ℕ → ℤ × ℤ) (p : ∀ n, grid.Walk x (y n)) (hp : ∀ n, IsGeodesic ω (p n))
    (hlen : ∀ k, ∀ᶠ n in atTop, k ≤ (p n).length) :
    ∃ g ∈ rays ω x, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ k, ∀ᶠ n in atTop,
        (∀ i ≤ k, (p (φ n)).getVert i = g i) ∧ k ≤ (p (φ n)).length := by
  let f : ℕ → ℕ → ℤ × ℤ := fun n k => (p n).getVert k
  have hf : ∀ n, f n ∈ R418.Trap.pathBox x := by
    intro n
    exact R418.Trap.getVert_mem_pathBox (p n)
  obtain ⟨g, -, φ, hφ, hconv⟩ := (R418.Trap.isCompact_pathBox x).tendsto_subseq hf
  have hφle : ∀ n, n ≤ φ n := by
    intro n
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
        have hstep : φ n < φ (n + 1) := hφ (by omega)
        omega
  have hcoord (k : ℕ) : ∀ᶠ n in atTop, f (φ n) k = g k := by
    have heval : Tendsto (fun q : ℕ → ℤ × ℤ => q k) (𝓝 g) (𝓝 (g k)) :=
      (continuous_apply k).tendsto g
    exact (heval.comp hconv).eventually
      ((isOpen_discrete ({g k} : Set (ℤ × ℤ))).mem_nhds rfl)
  have hcoords (k : ℕ) : ∀ᶠ n in atTop, ∀ i ≤ k, f (φ n) i = g i := by
    induction k with
    | zero =>
        filter_upwards [hcoord 0] with n hn i hi
        have : i = 0 := by omega
        subst i
        exact hn
    | succ k ih =>
        filter_upwards [ih, hcoord (k + 1)] with n hprev hlast i hi
        rcases lt_or_eq_of_le hi with hlt | rfl
        · exact hprev i (by omega)
        · simpa using hlast
  have hlenφ (k : ℕ) : ∀ᶠ n in atTop, k ≤ (p (φ n)).length := by
    obtain ⟨N, hN⟩ := (eventually_atTop.1 (hlen k))
    filter_upwards [eventually_ge_atTop N] with n hn
    exact hN (φ n) (hn.trans (hφle n))
  have happrox : ∀ k, ∃ (z : ℤ × ℤ) (q : grid.Walk x z), IsGeodesic ω q ∧ k ≤ q.length ∧
      ∀ i ≤ k, q.getVert i = g i := by
    intro k
    obtain ⟨n, hn⟩ := (hcoords k).and (hlenφ k) |>.exists
    refine ⟨y (φ n), p (φ n), hp (φ n), hn.2, ?_⟩
    simpa only [f] using hn.1
  have hg : g ∈ rays ω x := R418.Trap.mem_rays_of_approx happrox
  exact ⟨g, hg, φ, hφ, fun k => (hcoords k).and (hlenφ k)⟩

/-- A ray lying in a wedge and leaving both boundary rays by depth `m` gives a third end
strictly between those boundaries. -/
theorem empty_wedge_ray_contradiction {ω : Config} (hω : IsMetricConfig ω) {x : ℤ × ℤ}
    {Rm Rp E g : ℕ → ℤ × ℤ} (hRm : Rm ∈ rays ω x) (hRp : Rp ∈ rays ω x)
    (hE : E ∈ rays ω x) (hext : EndsCCW Rp E Rm)
    (hempty : ∀ g ∈ rays ω x, ¬ EndsCCW Rm g Rp) {m : ℕ}
    (hg : g ∈ rays ω x) (hRmPrefix : ¬ AgreeUpTo g Rm m) (hRpPrefix : ¬ AgreeUpTo g Rp m)
    (hW : ∀ n, g n ∈ wedge Rm Rp E hω hRm hRp hE (Or.inr hext)) : False := by
  have hne : Rm ≠ Rp := hext.left_ne_right.symm
  have hnotRm : g m ∉ range Rm := by
    intro hz
    obtain ⟨j, hj⟩ := hz
    obtain ⟨q, hq, hqLength, hqVert⟩ := R418.Trap.exists_walk_of_ray hg m
    have hqEnd : q.getVert q.length = Rm j := by
      calc
        q.getVert q.length = q.getVert m := by rw [hqLength]
        _ = g m := hqVert m le_rfl
        _ = Rm j := hj.symm
    obtain ⟨_, hPrefix⟩ :=
      R418.Trap.walk_eq_ray_of_getVert_eq hω.2.2 hq hRm le_rfl hqEnd
    apply hRmPrefix
    intro i hi
    exact (hqVert i hi).symm.trans (hPrefix i (by omega))
  have hnotRp : g m ∉ range Rp := by
    intro hz
    obtain ⟨j, hj⟩ := hz
    obtain ⟨q, hq, hqLength, hqVert⟩ := R418.Trap.exists_walk_of_ray hg m
    have hqEnd : q.getVert q.length = Rp j := by
      calc
        q.getVert q.length = q.getVert m := by rw [hqLength]
        _ = g m := hqVert m le_rfl
        _ = Rp j := hj.symm
    obtain ⟨_, hPrefix⟩ :=
      R418.Trap.walk_eq_ray_of_getVert_eq hω.2.2 hq hRp le_rfl hqEnd
    apply hRpPrefix
    intro i hi
    exact (hqVert i hi).symm.trans (hPrefix i (by omega))
  have hnotArms : g m ∉ range Rm ∪ range Rp := by
    simpa only [mem_union, not_or] using And.intro hnotRm hnotRp
  have hwedge := (mem_wedge_iff_of_endsCCW hω hRm hRp hE hext (g m)).1 (hW m)
  have hright : IsRightOf (lineOfRays Rm Rp) (g m) := by
    rcases hwedge with h | h | h
    · exact False.elim (hnotRm h)
    · exact False.elim (hnotRp h)
    · exact h
  have hRmG : Rm ≠ g := by
    intro h
    exact hnotRm ⟨m, congrFun h m⟩
  have hGRp : g ≠ Rp := by
    intro h
    exact hnotRp ⟨m, (congrFun h m).symm⟩
  have hTree : TreeSBtw Rm g Rp :=
    (treeSBtw_iff_isRightOf_lineOfRays hω hRm hRp hg hne hnotArms).2 hright
  have hEnds : EndsCCW Rm g Rp :=
    (endsCCW_iff_treeSBtw hω hRm hg hRp hRmG hGRp hne).2 hTree
  exact hempty g hg hEnds

end AhlbergHoffman.A2.PartC
