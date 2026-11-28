/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Route.FusionForcingAux
public import AhlbergHoffman.A2.Core.Metric

/-!
# The forcing step of capped connector fusion

After lowering an edge `e` of a ray `h`, a connector path of small excess
beats every path avoiding `e`; the geodesics to late `h m` pass through the endpoint of `e`, and by
uniqueness of finite geodesics they glue to a ray coalescing with `h`.
-/

@[expose] public section

open scoped NNReal

namespace AhlbergHoffman.A2.PartD

/-- **Forcing**: deterministic. Let `h` be a ray from `v` in `ω` and in the
metric configuration `ω' = lowerEdge ω e s`, traversing `e` at index `j`, with `ω e > t`, `s < t - δ`, and let `π`
be a walk from `x` to `h q` (`q ≤ j`) of continuing excess `< δ/4`: for all large `m`,
`cost π + T(h q, h m) < T(x, h m) + δ/4`. Then in `ω'` the geodesics from `x` to late `h m` all traverse `e`
forward and then follow `h`, so there is a geodesic ray from `x` in `ω'` coalescing with `h`. -/
theorem exists_coalescing_ray_after_lowering_proof {ω : Config} {e : Edge} {s : ℝ≥0}
    (hω' : IsMetricConfig (lowerEdge ω e s)) {v x : ℤ × ℤ} {h : ℕ → ℤ × ℤ} (hh : h ∈ rays ω v)
    (hh' : h ∈ rays (lowerEdge ω e s) v) {j q : ℕ} (hj : s(h j, h (j + 1)) = (e : Sym2 (ℤ × ℤ)))
    (hqj : q ≤ j) {t δ : ℝ} (hδ : 0 < δ) (ht : t < ω e) (hs : (s : ℝ) < t - δ) (π : grid.Walk x (h q))
    (hconn : ∃ m0, ∀ m ≥ m0, (walkCost ω π : ℝ) + passageTime ω (h q) (h m) <
      passageTime ω x (h m) + δ / 4) :
    ∃ ρ ∈ rays (lowerEdge ω e s) x, Coalesce ρ h := by
  have hlow : lowerEdge ω e s = Function.update ω e s := rfl
  rw [hlow] at hω' hh' ⊢
  obtain ⟨hpos, -, huniq⟩ := hω'
  have hr := hh.2
  have hr' := hh'.2
  obtain ⟨-, hadj, -⟩ := hh
  have hse : s ≤ ω e := by
    have : (s : ℝ) ≤ ω e := by linarith
    exact_mod_cast this
  have hgap : (δ : ℝ) < ω e - s := by linarith
  obtain ⟨m0, hm0⟩ := hconn
  obtain ⟨P, hP, -⟩ := huniq x (h (j + 1))
  -- the claim: for large `n` the concatenation is a geodesic of the lowered configuration
  have claim : ∀ n, m0 ≤ n →
      IsGeodesic (Function.update ω e s)
        (P.append (fusionSeg h hadj (j + 1) (j + 1 + n) (by omega))) := by
    intro n hn
    set m := j + 1 + n with hm
    have hmm0 : m ≥ m0 := by omega
    have hconnm := hm0 m hmm0
    obtain ⟨G, hG, -⟩ := huniq x (h m)
    -- the competing path through `e`
    set S := fusionSeg h hadj q m (by omega) with hS
    have hSgeo : IsGeodesic ω S := fusionSeg_isGeodesic hr hadj q m (by omega)
    have hSgeo' : IsGeodesic (Function.update ω e s) S := fusionSeg_isGeodesic hr' hadj q m (by omega)
    have hSpath : S.IsPath := Glue.isPath_of_isGeodesic hpos hSgeo'
    have hSe : (e : Sym2 (ℤ × ℤ)) ∈ S.edges := by
      rw [← hj]
      exact fusionSeg_edge_mem h hadj q m (by omega) hqj (by omega)
    have hScost := PartB.Transfer.walkCost_update_eq_of_mem_edges (ω := ω) (s := s) hSpath hSe
    have hSω : (walkCost ω S : ℝ) = passageTime ω (h q) (h m) := by
      have := hSgeo
      unfold IsGeodesic at this
      rw [this]
    have hπ : walkCost (Function.update ω e s) π ≤ walkCost ω π :=
      R418.Trap.walkCost_mono (fun f => by
        by_cases hf : f = e
        · subst f; simpa using hse
        · rw [Function.update_of_ne hf]) π
    have hW : (walkCost (Function.update ω e s) (π.append S) : ℝ) <
        passageTime ω x (h m) - 3 * δ / 4 := by
      rw [Glue.walkCost_append]
      push_cast
      have : (walkCost (Function.update ω e s) π : ℝ) ≤ walkCost ω π := by exact_mod_cast hπ
      linarith
    have hGW : (walkCost (Function.update ω e s) G : ℝ) ≤
        walkCost (Function.update ω e s) (π.append S) := by
      have := hG
      unfold IsGeodesic at this
      rw [this]
      exact_mod_cast Glue.passageTime_le _ _
    have hGe : (e : Sym2 (ℤ × ℤ)) ∈ G.edges := by
      by_contra hno
      have h1 := PartB.Transfer.walkCost_update_eq_of_not_mem_edges (ω := ω) (s := s) G hno
      have h2 : (passageTime ω x (h m) : ℝ) ≤ walkCost ω G := by
        exact_mod_cast Glue.passageTime_le ω G
      rw [h1] at hGW
      linarith
    have hmem : h (j + 1) ∈ G.support := by
      rw [← hj] at hGe
      exact SimpleGraph.Walk.snd_mem_support_of_mem_edges G hGe
    have hsplit := SimpleGraph.Walk.take_spec G hmem
    obtain ⟨hA, hB⟩ := fusion_isGeodesic_of_append
      (by rwa [hsplit] : IsGeodesic (Function.update ω e s)
        ((G.takeUntil (h (j + 1)) hmem).append (G.dropUntil (h (j + 1)) hmem)))
    have hPA : P = G.takeUntil (h (j + 1)) hmem := (huniq x (h (j + 1))).unique hP hA
    have hBS : G.dropUntil (h (j + 1)) hmem = fusionSeg h hadj (j + 1) m (by omega) :=
      (huniq (h (j + 1)) (h m)).unique hB (fusionSeg_isGeodesic hr' hadj (j + 1) m (by omega))
    rw [hPA, ← hBS, hsplit]
    exact hG
  -- the glued ray
  refine ⟨fun k => if k < P.length then P.getVert k else h (j + 1 + (k - P.length)), ?_, ?_⟩
  · apply R418.Trap.mem_rays_of_approx
    intro k
    refine ⟨h (j + 1 + max m0 k), P.append (fusionSeg h hadj (j + 1) (j + 1 + max m0 k) (by omega)),
      claim _ (le_max_left _ _), ?_, ?_⟩
    · rw [SimpleGraph.Walk.length_append, fusionSeg_length]
      have := le_max_right m0 k
      omega
    · intro i hi
      rw [SimpleGraph.Walk.getVert_append]
      by_cases hiP : i < P.length
      · simp [hiP]
      · simp only [hiP, ite_false]
        rw [fusionSeg_getVert _ _ _ _ _ _ (by have := le_max_right m0 k; omega)]
  · refine ⟨P.length, j + 1, fun k => ?_⟩
    simp

/-- A geodesic of `ω` stays a geodesic after lowering `e = {y, z}` as soon as every walk through `y` costs at
least `ω e - s` more than the geodesic. -/
theorem fusion_isGeodesic_update_of_defect {ω : Config} {e : Edge} {s : ℝ≥0}
    (hpos : ∀ f : Edge, 0 < ω f) (hse : s ≤ ω e) {u w y z : ℤ × ℤ}
    (he : (e : Sym2 (ℤ × ℤ)) = s(y, z)) {p : grid.Walk u w} (hp : IsGeodesic ω p)
    (hcond : (passageTime ω u w : ℝ) + ((ω e : ℝ) - s) ≤ passageTime ω u y + passageTime ω y w) :
    IsGeodesic (Function.update ω e s) p := by
  by_cases hme : (e : Sym2 (ℤ × ℤ)) ∈ p.edges
  · exact PartB.Transfer.isGeodesic_update_of_mem_edges hse (Glue.isPath_of_isGeodesic hpos hp) hp hme
  · have hc := PartB.Transfer.walkCost_update_eq_of_not_mem_edges (ω := ω) (s := s) p hme
    have hn : Nonempty (grid.Walk u w) := ⟨p⟩
    change walkCost (Function.update ω e s) p = _
    refine le_antisymm ?_ (Glue.passageTime_le _ p)
    rw [hc]
    refine le_ciInf fun W => ?_
    refine le_trans ?_ (PartB.Transfer.walkCost_bypass_le _ W)
    have hpw : (walkCost ω p : ℝ) = passageTime ω u w := by
      have := hp
      unfold IsGeodesic at this
      rw [this]
    have hWb : (passageTime ω u w : ℝ) ≤ walkCost ω W.bypass := by
      exact_mod_cast Glue.passageTime_le ω W.bypass
    suffices (walkCost ω p : ℝ) ≤ walkCost (Function.update ω e s) W.bypass by
      exact_mod_cast this
    by_cases hmb : (e : Sym2 (ℤ × ℤ)) ∈ W.bypass.edges
    · have h1 := PartB.Transfer.walkCost_le_update_add hse W.bypass_isPath
      have hy : y ∈ W.bypass.support := by
        rw [he] at hmb
        exact SimpleGraph.Walk.fst_mem_support_of_mem_edges _ hmb
      have hsp := SimpleGraph.Walk.take_spec W.bypass hy
      have h2 : (walkCost ω W.bypass : ℝ) =
          walkCost ω (W.bypass.takeUntil y hy) + walkCost ω (W.bypass.dropUntil y hy) := by
        conv_lhs => rw [← hsp]
        rw [Glue.walkCost_append]; push_cast; ring
      have h3 : (passageTime ω u y : ℝ) ≤ walkCost ω (W.bypass.takeUntil y hy) := by
        exact_mod_cast Glue.passageTime_le ω _
      have h4 : (passageTime ω y w : ℝ) ≤ walkCost ω (W.bypass.dropUntil y hy) := by
        exact_mod_cast Glue.passageTime_le ω _
      linarith
    · rw [PartB.Transfer.walkCost_update_eq_of_not_mem_edges (ω := ω) (s := s) _ hmb]
      linarith

/-- **Lowering preserves boundary rays, first half**: deterministic. If `G` is a ray
from `0` of a metric configuration with Busemann function `B`, the weight of `e = {y, z}` is at most `M`, and both
endpoints have defect `T(0,·) - B(0,·) > 3M`, then lowering `e` (to any `s ∈ (0, ω e]`) leaves `G` a ray. -/
theorem lowerEdge_preserves_boundary_ray_proof {ω : Config} (hω : IsMetricConfig ω) {G : ℕ → ℤ × ℤ}
    (hG : G ∈ rays ω 0) {B : ℤ × ℤ → ℤ × ℤ → ℝ} (hB : IsBusemann ω G B) {M : ℝ} {e : Edge} {y z : ℤ × ℤ}
    (he : (e : Sym2 (ℤ × ℤ)) = s(y, z)) (hw : (ω e : ℝ) ≤ M)
    (hy : 3 * M < (passageTime ω 0 y : ℝ) - B 0 y)
    {s : ℝ≥0} (hs0 : 0 < s) (hs : s ≤ ω e) : G ∈ rays (lowerEdge ω e s) 0 := by
  have hlow : lowerEdge ω e s = Function.update ω e s := rfl
  rw [hlow]
  have hMpos : 0 < M := lt_of_lt_of_le (by exact_mod_cast hω.1 e) hw
  have hlim := hB 0 y
  have hev : ∀ᶠ k in Filter.atTop,
      (passageTime ω 0 (G k) : ℝ) - passageTime ω y (G k) < B 0 y + M :=
    hlim.eventually (gt_mem_nhds (by linarith))
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.1 hev
  apply R418.Trap.mem_rays_of_approx
  intro k
  obtain ⟨p, hp, hlen, hget⟩ := R418.Trap.exists_walk_of_ray hG (max k K)
  refine ⟨G (max k K), p, ?_, by omega, fun i hi => hget i (by omega)⟩
  have hKk := hK (max k K) (le_max_right _ _)
  have hyw := AhlbergHoffman.Shape.passageTime_triangle ω 0 y (G (max k K))
  have h0 : (0 : ℤ × ℤ) = G 0 := hG.1.symm
  refine fusion_isGeodesic_update_of_defect hω.1 hs he hp ?_
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs0
  have hs'' : (s : ℝ) ≤ ω e := by exact_mod_cast hs
  have hT : (passageTime ω 0 (G (max k K)) : ℝ) ≤ passageTime ω 0 y + passageTime ω y (G (max k K)) := by
    exact_mod_cast hyw
  linarith

end AhlbergHoffman.A2.PartD
