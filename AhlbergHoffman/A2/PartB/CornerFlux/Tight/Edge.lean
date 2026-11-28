/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.CornerFlux.Variation
public import AhlbergHoffman.A2.PartB.CornerAux.Endpoint

/-!
# Edge calibration of prefix limits and continuity of edge coordinates

A prefix limit of finite geodesics towards a ray is calibrated at every step by the
Busemann function of that ray, and the coordinates of the variation path on a lattice
edge are continuous in the parameter.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartB.CornerFlux

open AhlbergHoffman.R418.Trap

/-- A vertex of a geodesic walk splits its passage time. -/
theorem passageTime_geodesic_split {ω : Config} {u v : Vertex} {p : grid.Walk u v}
    (hp : IsGeodesic ω p) (n : ℕ) :
    (passageTime ω u v : ℝ) =
      passageTime ω u (p.getVert n) + passageTime ω (p.getVert n) v := by
  have h1 := walkCost_take_add_drop ω p n
  have h2 := isGeodesic_take hp n
  have h3 := isGeodesic_drop hp n
  rw [IsGeodesic] at hp h2 h3
  rw [hp] at h1
  rw [h2, h3] at h1
  exact_mod_cast h1.symm

/-- Prefix limits of geodesics towards a ray are calibrated by its Busemann function. -/
theorem busemann_tight_of_prefixLimit {ω : Config} {x : Vertex} {r k : Ray}
    {B : Cocycle} (hB : IsBusemann ω r B) (hk : IsGeodesicPrefixLimit ω x r k)
    (m : ℕ) : B (k m) (k (m + 1)) = (passageTime ω (k m) (k (m + 1)) : ℝ) := by
  have hfreq : ∃ᶠ j in atTop,
      (passageTime ω (k m) (r j) : ℝ) - passageTime ω (k (m + 1)) (r j) =
        (passageTime ω (k m) (k (m + 1)) : ℝ) := by
    refine (hk (m + 1)).mono fun j hj => ?_
    obtain ⟨p, hp, hlen, hagree⟩ := hj
    have e0 : p.getVert m = k m := hagree m (by omega)
    have e1 : p.getVert (m + 1) = k (m + 1) := hagree (m + 1) le_rfl
    have hq := isGeodesic_drop hp m
    have hsplit := passageTime_geodesic_split hq 1
    rw [SimpleGraph.Walk.drop_getVert, e0, e1] at hsplit
    linarith only [hsplit]
  exact tendsto_nhds_unique_of_frequently_eq (hB (k m) (k (m + 1))) tendsto_const_nhds hfreq

variable {ω : Config} {Ga Gb : Config → Vertex → Ray} {L : ℝ} {B : ℝ → Cocycle}
  {τ : ℕ → ℝ} {σ : ℕ → Ray} {Ba Bb : Cocycle}

/-- Positively oriented edge coordinates of the variation path are continuous in the parameter. -/
theorem tendsto_edgeValue_of_tendsto (h : VariationPath ω Ga Gb L B τ σ Ba Bb)
    (e : EdgeIndex) {s : ℕ → ℝ} {t : ℝ} (hs : ∀ n, s n ∈ Set.Icc 0 L)
    (ht : t ∈ Set.Icc 0 L) (hlim : Tendsto s atTop (𝓝 t)) :
    Tendsto (fun n => edgeValue (B (s n)) e) atTop (𝓝 (edgeValue (B t) e)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hz : Tendsto (fun n => (edgeCoeff e)⁻¹ * |s n - t|) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => |s n - t|) atTop (𝓝 0) := by
      have := (hlim.sub_const t).abs
      simpa using this
    simpa using h1.const_mul (edgeCoeff e)⁻¹
  refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_) hz
  rw [Real.dist_eq]
  exact h.edge_lipschitz e (s n) t (hs n) ht

/-- Coordinates on a lattice edge are continuous in the parameter. -/
theorem tendsto_adj_of_tendsto (h : VariationPath ω Ga Gb L B τ σ Ba Bb)
    {a b : Vertex} (hab : grid.Adj a b) {s : ℕ → ℝ} {t : ℝ}
    (hs : ∀ n, s n ∈ Set.Icc 0 L) (ht : t ∈ Set.Icc 0 L)
    (hlim : Tendsto s atTop (𝓝 t)) :
    Tendsto (fun n => B (s n) a b) atTop (𝓝 (B t a b)) := by
  obtain ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := exists_edgeIndex_of_adj hab
  · exact tendsto_edgeValue_of_tendsto h e hs ht hlim
  · have key := (tendsto_edgeValue_of_tendsto h e hs ht hlim).neg
    have hrev : ∀ u, u ∈ Set.Icc 0 L → B u (edgeHead e) e.1 = -edgeValue (B u) e := by
      intro u hu
      rw [(h.additive u hu).reverse]
      rfl
    have : (fun n => B (s n) (edgeHead e) e.1) = fun n => -edgeValue (B (s n)) e :=
      funext fun n => hrev _ (hs n)
    rw [this, hrev t ht]
    exact key

end AhlbergHoffman.A2.PartB.CornerFlux
