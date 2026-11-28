/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartE.Infra.Excess.Basic
public import AhlbergHoffman.A2.PartB.TransferAux.Edge
public import AhlbergHoffman.A2.Core.Metric

/-!
# Passage times and excess after lowering an edge of a geodesic ray

Facts used in the pathwise lowering argument for the divergence of the excess (items (3)–(4) of the argument).
Let `g` be a ray of `ω` from `x` which traverses the edge `e` at index `i`, let `ω' = ω^{e → s}` with
`s ≤ ω e`, write `d = ω e - s`, and `z = g m` with `m ≥ i + 1`.

* `passageTime_update_ray_of_edge`: `T_{ω'}(x, g_m) = T_ω(x, g_m) - d`.
* `eventually_passageTime_update_eq`: if `rayExcess ω x z ρ + d < 2 T_ω(g_{i+1}, z)` for a ray `ρ`
  of `ω` from `x` (and `ω'` is metric), then `T_{ω'}(z, ρ_k) = T_ω(z, ρ_k)` for all large `k`. A walk from
  `z` to `ρ_k` through `e` visits `g_{i+1}`, which costs it at least `2 T_ω(g_{i+1}, z) - d` more than the
  excess sequence `f_k = T(x,z) + T(z,ρ_k) - T(x,ρ_k)`, but `f_k` is eventually below that.
* `rayExcess_update_eq_sub`: `rayExcess ω' x g_m ρ = rayExcess ω x g_m ρ - d`.
-/

@[expose] public section

open Filter
open scoped NNReal Topology

namespace AhlbergHoffman.A2.PartE

/-- **S8a** (P3). The passage time from `x` to `g_m`, `m ≥ i + 1`, drops by exactly the lowering
`ω e - s`: the prefix `g[0, m]` is a simple `ω`-geodesic through `e`, and stays a geodesic. -/
theorem passageTime_update_ray_of_edge {ω : Config} {e : Edge} {s : ℝ≥0} (hω : IsMetricConfig ω)
    (hs : s ≤ ω e) {x : ℤ × ℤ} {g : ℕ → ℤ × ℤ} (hg : g ∈ rays ω x) {i m : ℕ}
    (hi : s(g i, g (i + 1)) = (e : Sym2 (ℤ × ℤ))) (him : i + 1 ≤ m) :
    (passageTime (Function.update ω e s) x (g m) : ℝ) = passageTime ω x (g m) - ((ω e : ℝ) - s) := by
  obtain ⟨p, hp, hlen, hagree⟩ := R418.Trap.exists_walk_of_ray hg m
  have hip : i < p.length := by omega
  have hmem : (e : Sym2 (ℤ × ℤ)) ∈ p.edges := by
    rw [← hi, ← hagree i (by omega), ← hagree (i + 1) (by omega)]
    exact PartB.Transfer.edge_mem_of_getVert p hip
  have hpath : p.IsPath := Glue.isPath_of_isGeodesic hω.1 hp
  have hgeo' : IsGeodesic (Function.update ω e s) p :=
    PartB.Transfer.isGeodesic_update_of_mem_edges hs hpath hp hmem
  have h1 := PartB.Transfer.walkCost_update_eq_of_mem_edges (ω := ω) (s := s) hpath hmem
  have h2 : (passageTime (Function.update ω e s) x (g m) : ℝ) =
      walkCost (Function.update ω e s) p := by rw [hgeo']
  have h3 : (passageTime ω x (g m) : ℝ) = walkCost ω p := by rw [hp]
  rw [h2, h3, h1]

/-- **S8b** (P5). If `rayExcess ω x (g m) ρ + (ω e - s) < 2 T_ω(g_{i+1}, g_m)`, the passage times from
`g_m` to the points of `ρ` do not see the lowering of `e` for all large `k`. -/
theorem eventually_passageTime_update_eq {ω : Config} {e : Edge} {s : ℝ≥0}
    (hω' : IsMetricConfig (Function.update ω e s)) (hs : s ≤ ω e) {x : ℤ × ℤ}
    {g : ℕ → ℤ × ℤ} (hg : g ∈ rays ω x) {i : ℕ} (hi : s(g i, g (i + 1)) = (e : Sym2 (ℤ × ℤ)))
    {ρ : ℕ → ℤ × ℤ} (hρ : ρ ∈ rays ω x) {m : ℕ} (hm : i + 1 ≤ m)
    (hsmall : rayExcess ω x (g m) ρ + ((ω e : ℝ) - s) < 2 * passageTime ω (g (i + 1)) (g m)) :
    ∀ᶠ k in atTop, passageTime (Function.update ω e s) (g m) (ρ k) = passageTime ω (g m) (ρ k) := by
  have hmono : ∀ f, Function.update ω e s f ≤ ω f := by
    intro f
    by_cases hf : f = e
    · subst f
      simpa only [Function.update_self] using hs
    · rw [Function.update_of_ne hf]
  have hlt : ⨅ k : ℕ, ((passageTime ω x (g m) : ℝ) + passageTime ω (g m) (ρ k) -
      passageTime ω x (ρ k)) < 2 * passageTime ω (g (i + 1)) (g m) - ((ω e : ℝ) - s) := by
    rw [← rayExcess_eq_iInf hρ]
    linarith
  obtain ⟨k₀, hk₀⟩ := exists_lt_of_ciInf_lt hlt
  refine eventually_atTop.2 ⟨k₀, fun k hk => ?_⟩
  have hfk := antitone_excessSeq hρ (g m) hk
  have hfk' : (passageTime ω x (g m) : ℝ) + passageTime ω (g m) (ρ k) - passageTime ω x (ρ k) <
      2 * passageTime ω (g (i + 1)) (g m) - ((ω e : ℝ) - s) := lt_of_le_of_lt hfk hk₀
  have hadd := R418.passageTime_ray_add hg (Nat.zero_le (i + 1)) hm
  rw [hg.1] at hadd
  have hle : passageTime (Function.update ω e s) (g m) (ρ k) ≤ passageTime ω (g m) (ρ k) :=
    R418.Trap.passageTime_mono hmono _ _
  refine le_antisymm hle ?_
  obtain ⟨π, hπ, -⟩ := hω'.2.2 (g m) (ρ k)
  have hπpath : π.IsPath := Glue.isPath_of_isGeodesic hω'.1 hπ
  have hπcost : (passageTime (Function.update ω e s) (g m) (ρ k) : ℝ) =
      walkCost (Function.update ω e s) π := by rw [hπ]
  by_cases he : (e : Sym2 (ℤ × ℤ)) ∈ π.edges
  · exfalso
    have hq : g (i + 1) ∈ π.support := by
      rw [← hi] at he
      exact SimpleGraph.Walk.snd_mem_support_of_mem_edges π he
    have hupd := PartB.Transfer.walkCost_le_update_add hs hπpath
    have hsp := SimpleGraph.Walk.take_spec π hq
    have h2 : (walkCost ω π : ℝ) =
        walkCost ω (π.takeUntil (g (i + 1)) hq) + walkCost ω (π.dropUntil (g (i + 1)) hq) := by
      conv_lhs => rw [← hsp]
      rw [Glue.walkCost_append]; push_cast; ring
    have h3 : (passageTime ω (g m) (g (i + 1)) : ℝ) ≤ walkCost ω (π.takeUntil (g (i + 1)) hq) := by
      exact_mod_cast Glue.passageTime_le ω _
    have h4 : (passageTime ω (g (i + 1)) (ρ k) : ℝ) ≤ walkCost ω (π.dropUntil (g (i + 1)) hq) := by
      exact_mod_cast Glue.passageTime_le ω _
    have h5 := R418.passageTime_tri ω x (g (i + 1)) (ρ k)
    have h6 := R418.passageTime_comm ω (g m) (g (i + 1))
    have h7 : (passageTime (Function.update ω e s) (g m) (ρ k) : ℝ) ≤ passageTime ω (g m) (ρ k) := by
      exact_mod_cast hle
    linarith
  · have h1 := PartB.Transfer.walkCost_update_eq_of_not_mem_edges (ω := ω) (s := s) π he
    have h2 : passageTime ω (g m) (ρ k) ≤ walkCost ω π := Glue.passageTime_le ω π
    rw [← h1] at h2
    calc passageTime ω (g m) (ρ k) ≤ walkCost (Function.update ω e s) π := h2
      _ = passageTime (Function.update ω e s) (g m) (ρ k) := hπ

/-- The excess sequence tends to the excess along a ray from the root. -/
private theorem lowering_tendsto_excessSeq {ω : Config} {x z : ℤ × ℤ} {ρ : ℕ → ℤ × ℤ}
    (hρ : ρ ∈ rays ω x) :
    Tendsto (fun k => (passageTime ω x z : ℝ) + passageTime ω z (ρ k) - passageTime ω x (ρ k))
      atTop (𝓝 (rayExcess ω x z ρ)) := by
  have hB := isBusemann_limBusemann hρ.2 x z
  have := (tendsto_const_nhds (x := (passageTime ω x z : ℝ))).sub hB
  refine this.congr fun k => ?_
  ring

/-- **S8c** (P6). The excess of `g_m` over `ρ` drops by exactly `ω e - s`. -/
theorem rayExcess_update_eq_sub {ω : Config} {e : Edge} {s : ℝ≥0} (hω : IsMetricConfig ω)
    (hω' : IsMetricConfig (Function.update ω e s)) (hs : s ≤ ω e) {x : ℤ × ℤ} {g : ℕ → ℤ × ℤ}
    (hg : g ∈ rays ω x) {i : ℕ}
    (hi : s(g i, g (i + 1)) = (e : Sym2 (ℤ × ℤ))) {ρ : ℕ → ℤ × ℤ} (hρ : ρ ∈ rays ω x)
    (hρ' : ρ ∈ rays (Function.update ω e s) x)
    (hT : ∀ k, passageTime (Function.update ω e s) x (ρ k) = passageTime ω x (ρ k))
    {m : ℕ} (hm : i + 1 ≤ m)
    (hsmall : rayExcess ω x (g m) ρ + ((ω e : ℝ) - s) < 2 * passageTime ω (g (i + 1)) (g m)) :
    rayExcess (Function.update ω e s) x (g m) ρ = rayExcess ω x (g m) ρ - ((ω e : ℝ) - s) := by
  have h8a := passageTime_update_ray_of_edge hω hs hg hi hm
  have h8b := eventually_passageTime_update_eq hω' hs hg hi hρ hm hsmall
  have hlim := lowering_tendsto_excessSeq (z := g m) hρ
  have hlim' := lowering_tendsto_excessSeq (z := g m) hρ'
  have hlim2 := hlim.sub_const (((ω e : ℝ) - s))
  refine tendsto_nhds_unique hlim' (hlim2.congr' ?_)
  filter_upwards [h8b] with k hk
  rw [hk, h8a]
  have hTk : (passageTime (Function.update ω e s) x (ρ k) : ℝ) = passageTime ω x (ρ k) := by
    rw [hT k]
  rw [hTk]
  ring

end AhlbergHoffman.A2.PartE
