/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartE.Infra.Excess.Divergence
public import AhlbergHoffman.A2.PartB.CornerFlux.Direction.LevelAe

/-!
# Divergence of the Busemann functions at the nodes of a variation path

Facts used in the proof of divergence of the excess.

Let `VariationPath ω Ga Gb L B τ σ Ba Bb` be a variation path between the Busemann functions of the canonical
rays `Ga`, `Gb`, with selected rays `σ n` of Busemann function `B (τ n)`.

* Moving the roots of the two end rays of an `EndsCCW` triple along coalescence preserves it.
* The limiting Busemann function of the selected ray `σ n` is `B (τ n)`.
* The node comparison. A ray `w` before the selected ray `σ i` along which the Busemann function falls
  by `K`, and the third canonical ray `Gm`, force `B (τ j)` to fall by `K` for every later selected ray.
* An upper bound on `B (τ (n m))` along a sequence of nodes passes to the limit node `u`.
* If the canonical ray diverges from every interior ray and from `Gm`, then it diverges from `B u` for every
  node `u > 0` in the closure of the nodes.
-/

@[expose] public section

open Filter Set
open scoped Topology
open AhlbergHoffman AhlbergHoffman.A2

namespace AhlbergHoffman.A2.PartE

open PartB.CornerFlux

/-- **S9.** The counterclockwise order of `A, g, Z` is unchanged when `A` and `Z` are replaced by coalescing rays. -/
theorem endsCCW_root_change {ω : Config} (hω : IsMetricConfig ω) {A A' Z Z' g : ℕ → ℤ × ℤ}
    (hA : A ∈ rays ω (A 0)) (hA' : A' ∈ rays ω (A' 0)) (hZ : Z ∈ rays ω (Z 0))
    (hZ' : Z' ∈ rays ω (Z' 0)) (hcA : Coalesce A A') (hcZ : Coalesce Z Z')
    (h : EndsCCW A g Z) : EndsCCW A' g Z' := by
  have h1 : EndsCCW Z A g := h.rotate.rotate
  have h2 : EndsCCW Z' A g := (PartA.endsCCW_congr_coalesce hω hZ hZ' hcZ).1 h1
  have h3 : EndsCCW A g Z' := h2.rotate
  exact (PartA.endsCCW_congr_coalesce hω hA hA' hcA).1 h3

/-- The limiting Busemann function of the selected ray `σ n` is `B (τ n)`. -/
theorem limBusemann_selected_eq {ω : Config} {Ga Gb : Config → Vertex → Ray} {L : ℝ}
    {B : ℝ → Cocycle} {τ : ℕ → ℝ} {σ : ℕ → Ray} {Ba Bb : Cocycle}
    (hpath : VariationPath ω Ga Gb L B τ σ Ba Bb) (n : ℕ) (x z : Vertex) :
    limBusemann ω (σ n) x z = B (τ n) x z :=
  limBusemann_eq_of_isBusemann (hpath.isBusemann_selected n) x z

/-- **Node comparison.** A ray `w` before the selected ray `σ i` and the third canonical ray `Gm`, along both
of which the Busemann function falls by `K` below the canonical one, force the same for `B (τ j)` for every
later node `τ j`. -/
theorem busemann_node_comparison {ω : Config} (hω : IsMetricConfig ω)
    {Ga Gb Gm : Config → Vertex → Ray} {L : ℝ} {B : ℝ → Cocycle} {τ : ℕ → ℝ} {σ : ℕ → Ray}
    {Ba Bb : Cocycle} (hpath : VariationPath ω Ga Gb L B τ σ Ba Bb)
    (hGa : ∀ y, Ga ω y ∈ rays ω y) (hGb : ∀ y, Gb ω y ∈ rays ω y) (hGm : ∀ y, Gm ω y ∈ rays ω y)
    (hcoalA : ∀ y z, Coalesce (Ga ω y) (Ga ω z)) (hcoalB : ∀ y z, Coalesce (Gb ω y) (Gb ω z))
    (hcyc : ∀ y, EndsCCW (Ga ω y) (Gb ω y) (Gm ω y)) (x : Vertex) {i j : ℕ} (hij : τ i < τ j)
    {w : Ray} (hw : w ∈ rays ω x) (hwi : EndsCCW (Ga ω x) w (σ i)) {K : ℝ} (hK : 0 ≤ K) {z : Vertex}
    (h1 : limBusemann ω w x z < limBusemann ω (Ga ω x) x z - K)
    (h3 : limBusemann ω (Gm ω x) x z < limBusemann ω (Ga ω x) x z - K) :
    B (τ j) x z < limBusemann ω (Ga ω x) x z - K := by
  have hGa' : ∀ y, Ga ω y ∈ rays ω (Ga ω y 0) := fun y => by rw [(hGa y).1]; exact hGa y
  have hGb' : ∀ y, Gb ω y ∈ rays ω (Gb ω y 0) := fun y => by rw [(hGb y).1]; exact hGb y
  have hGm' : ∀ y, Gm ω y ∈ rays ω (Gm ω y 0) := fun y => by rw [(hGm y).1]; exact hGm y
  have hσ : ∀ n, σ n ∈ rays ω (σ n 0) := fun n => (hpath.selected_interior n).2.1
  -- the order of the selected rays, at the root `x`
  have hord : EndsCCW (Ga ω x) (σ i) (σ j) :=
    (PartA.endsCCW_congr_coalesce hω (hGa' 0) (hGa' x) (hcoalA 0 x)).1 (hpath.selected_order i j hij)
  have hwj : EndsCCW (Ga ω x) w (σ j) := PartA.endsCCW_trans hwi hord
  have hint : EndsCCW (Ga ω x) (σ j) (Gb ω x) :=
    endsCCW_root_change hω (hGa' (σ j 0)) (hGa' x) (hGb' (σ j 0)) (hGb' x)
      (hcoalA _ _) (hcoalB _ _) (hpath.selected_interior j).2.2
  have hjm : EndsCCW (Ga ω x) (σ j) (Gm ω x) := PartA.endsCCW_trans hint (hcyc x)
  have hw0 : w ∈ rays ω (w 0) := by rw [hw.1]; exact hw
  have := limBusemann_lt_of_endsCCW_four hω (hGa' x) hw0 (hσ j) (hGm' x) hwj hjm x z hK h1 h3
  rwa [limBusemann_selected_eq hpath j x z] at this

/-- An upper bound on `B (τ (n m)) x z` for all large `m` passes to the limit node `u`. -/
theorem le_of_forall_selected_le {ω : Config} {Ga Gb : Config → Vertex → Ray} {L : ℝ}
    {B : ℝ → Cocycle} {τ : ℕ → ℝ} {σ : ℕ → Ray} {Ba Bb : Cocycle}
    (hpath : VariationPath ω Ga Gb L B τ σ Ba Bb) {u : ℝ} (hu : u ∈ closure (range τ))
    {n : ℕ → ℕ} (hn : Tendsto (fun m => τ (n m)) atTop (𝓝 u)) (x z : Vertex) {c : ℝ}
    (h : ∀ᶠ m in atTop, B (τ (n m)) x z ≤ c) : B u x z ≤ c := by
  have hsub : closure (range τ) ⊆ Icc 0 L := hpath.params_bounded
  have hcont : ContinuousWithinAt (fun r => B r x z) (Icc 0 L) u :=
    (hpath.continuousOn_coordinate x z) u (hsub hu)
  have hmem : Tendsto (fun m => τ (n m)) atTop (𝓝[Icc 0 L] u) :=
    tendsto_nhdsWithin_iff.2 ⟨hn, Eventually.of_forall fun m => hsub (subset_closure ⟨n m, rfl⟩)⟩
  exact le_of_tendsto (hcont.tendsto.comp hmem) h

/-- **Divergence at a positive limit node `u`**: the canonical ray `Ga ω x` diverges from `B u` along itself. -/
theorem tendsto_limBusemann_sub_node {ω : Config} (hω : IsMetricConfig ω)
    {Ga Gb Gm : Config → Vertex → Ray} {L : ℝ} {B : ℝ → Cocycle} {τ : ℕ → ℝ} {σ : ℕ → Ray}
    {Ba Bb : Cocycle} (hpath : VariationPath ω Ga Gb L B τ σ Ba Bb)
    (hGa : ∀ y, Ga ω y ∈ rays ω y) (hGb : ∀ y, Gb ω y ∈ rays ω y) (hGm : ∀ y, Gm ω y ∈ rays ω y)
    (hcoalA : ∀ y z, Coalesce (Ga ω y) (Ga ω z)) (hcoalB : ∀ y z, Coalesce (Gb ω y) (Gb ω z))
    (hcyc : ∀ y, EndsCCW (Ga ω y) (Gb ω y) (Gm ω y))
    (hglob : ∀ x : Vertex, ∀ g' : Ray, g' ∈ rays ω (g' 0) →
      EndsCCW (Ga ω (g' 0)) g' (Gb ω (g' 0)) →
      ∃ w ∈ rays ω x, EndsCCW (Ga ω x) w (Gb ω x) ∧ EndsCCW (Ga ω x) w g')
    (x : Vertex)
    (hfirst : ∀ w : Ray, w ∈ rays ω x → EndsCCW (Ga ω x) w (Gb ω x) →
      Tendsto (fun m => limBusemann ω (Ga ω x) x (Ga ω x m) - limBusemann ω w x (Ga ω x m))
        atTop atTop)
    (hgrow : Tendsto (fun m => limBusemann ω (Ga ω x) x (Ga ω x m) -
      limBusemann ω (Gm ω x) x (Ga ω x m)) atTop atTop)
    {u : ℝ} (hu : u ∈ closure (range τ)) (hu0 : 0 < u) :
    Tendsto (fun m => limBusemann ω (Ga ω x) x (Ga ω x m) - B u x (Ga ω x m)) atTop atTop := by
  obtain ⟨i, hi⟩ := hpath.exists_selected_lt hu0
  obtain ⟨y, hy, hylim⟩ := mem_closure_iff_seq_limit.1 hu
  choose n hn using hy
  have hnlim : Tendsto (fun m => τ (n m)) atTop (𝓝 u) := by
    simpa only [hn] using hylim
  obtain ⟨hσi, hσint⟩ := (hpath.selected_interior i).2
  obtain ⟨w, hw, hwint, hwi⟩ := hglob x (σ i) hσi hσint
  have hσi0 : σ i 0 = σ i 0 := rfl
  refine tendsto_atTop.2 fun K => ?_
  have hev1 := (hfirst w hw hwint).eventually_gt_atTop (max K 0)
  have hev2 := hgrow.eventually_gt_atTop (max K 0)
  have hlater : ∀ᶠ l in atTop, τ i < τ (n l) := hnlim.eventually (lt_mem_nhds hi)
  filter_upwards [hev1, hev2] with m h1 h2
  have hle : B u x (Ga ω x m) ≤ limBusemann ω (Ga ω x) x (Ga ω x m) - max K 0 := by
    refine le_of_forall_selected_le hpath hu hnlim x (Ga ω x m) ?_
    filter_upwards [hlater] with l hl
    exact (busemann_node_comparison hω hpath hGa hGb hGm hcoalA hcoalB hcyc x hl hw
      (by simpa using hwi) (le_max_right K 0) (by linarith) (by linarith)).le
  linarith [le_max_left K 0]

end AhlbergHoffman.A2.PartE
