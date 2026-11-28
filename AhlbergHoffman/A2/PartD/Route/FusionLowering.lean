/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartB.TransferAux.Edge
public import AhlbergHoffman.R418.Rayb.Busemann
public import AhlbergHoffman.Infra.Shape.Theorem
public import AhlbergHoffman.Statements.BusemannLinearTo

/-!
# Deterministic edge-lowering lemmas of capped connector fusion

Lowering the weight of one edge keeps long geodesics through it, changes passage times by at most the
lowering, and leaves geodesics avoiding the edge unchanged.
-/

@[expose] public section

open Filter Topology
open scoped NNReal

namespace AhlbergHoffman.A2.PartD
open AhlbergHoffman.A2.PartB

section Basic

variable {ω : Config} {e : Edge} {s : ℝ≥0}

theorem fusLow_lowerEdge_eq : lowerEdge ω e s = Function.update ω e s := by
  unfold lowerEdge; congr

theorem fusLow_cost {u v : ℤ × ℤ} (p : grid.Walk u v) :
    (walkCost ω p : ℝ) = walkCost (lowerEdge ω e s) p +
      ((ω e : ℝ) - s) * (p.edges.count (e : Sym2 (ℤ × ℤ))) := by
  have h := R418.Trap.walkCost_raise (ω := lowerEdge ω e s) (ω' := ω) (e := e)
    (fun f hf => by rw [fusLow_lowerEdge_eq, Function.update_of_ne hf]) p
  have h2 : lowerEdge ω e s e = s := by rw [fusLow_lowerEdge_eq, Function.update_self]
  rw [h2] at h
  exact h

theorem fusLow_mono (hs : s ≤ ω e) (f : Edge) : lowerEdge ω e s f ≤ ω f := by
  rw [fusLow_lowerEdge_eq]
  by_cases hf : f = e
  · subst hf; simpa using hs
  · rw [Function.update_of_ne hf]

theorem fusLow_T_le (hs : s ≤ ω e) (u v : ℤ × ℤ) :
    passageTime (lowerEdge ω e s) u v ≤ passageTime ω u v :=
  R418.Trap.passageTime_mono (fusLow_mono hs) u v

theorem fusLow_T_ge (hs : s ≤ ω e) (u v : ℤ × ℤ) :
    (passageTime ω u v : ℝ) - ((ω e : ℝ) - s) ≤ passageTime (lowerEdge ω e s) u v := by
  have : Nonempty (grid.Walk u v) := R418.Exist.nonempty_walk u v
  have hT : (passageTime (lowerEdge ω e s) u v : ℝ) =
      ⨅ p : grid.Walk u v, (walkCost (lowerEdge ω e s) p : ℝ) := NNReal.coe_iInf _
  rw [hT]
  refine le_ciInf fun p => ?_
  have h1 := Transfer.walkCost_le_update_add (e := e) hs p.bypass_isPath
  have h2 : (passageTime ω u v : ℝ) ≤ walkCost ω p.bypass := by
    exact_mod_cast Glue.passageTime_le ω p.bypass
  have h3 : (walkCost (Function.update ω e s) p.bypass : ℝ) ≤ walkCost (lowerEdge ω e s) p := by
    rw [← fusLow_lowerEdge_eq]
    exact_mod_cast Transfer.walkCost_bypass_le _ p
  linarith

theorem fusLow_sub_nonneg (hs : s ≤ ω e) : (0 : ℝ) ≤ (ω e : ℝ) - s := sub_nonneg.2 (by exact_mod_cast hs)

theorem fusLow_not_mem_edges {u z : ℤ × ℤ} (p : grid.Walk u z) {g : ℕ → ℤ × ℤ}
    (hagree : ∀ i ≤ p.length, p.getVert i = g i) (hnot : ¬ RayUsesEdge g e) :
    (e : Sym2 (ℤ × ℤ)) ∉ p.edges := by
  intro hmem
  rw [SimpleGraph.Walk.edges, List.mem_map] at hmem
  obtain ⟨d, hd, hde⟩ := hmem
  obtain ⟨i, hi, hdi⟩ := List.mem_iff_getElem.1 hd
  have hi' : i < p.length := by rwa [SimpleGraph.Walk.length_darts] at hi
  apply hnot
  refine ⟨i, ?_⟩
  rw [← hagree i hi'.le, ← hagree (i + 1) hi', ← hde, ← hdi,
    SimpleGraph.Walk.darts_getElem_eq_getVert]
  rfl

/-- A ray of the lowered configuration avoiding `e` is a ray of the original one. -/
theorem fusLow_mem_rays_of_avoid (hs : s ≤ ω e) {a : ℤ × ℤ} {k : ℕ → ℤ × ℤ}
    (hk : k ∈ rays (lowerEdge ω e s) a) (hnot : ¬ RayUsesEdge k e) : k ∈ rays ω a := by
  apply R418.Trap.mem_rays_of_approx
  intro n
  obtain ⟨p, hp, hlen, hag⟩ := R418.Trap.exists_walk_of_ray hk n
  refine ⟨k n, p, ?_, hlen.ge, hag⟩
  have := fusLow_not_mem_edges p (fun i hi => hag i (hlen ▸ hi)) hnot
  exact Transfer.isGeodesic_of_update_of_not_mem_edges hs (by rwa [← fusLow_lowerEdge_eq]) this

end Basic

/-- **Lowering an edge, second half**: for `ω' = lowerEdge ω e s` with
`s ≤ ω e` and Busemann functions `B` of `h` in `ω`, `B'` in `ω'` (`q_h^v(x) = B v x`): if `h ∈ rays ω v` traverses
`e` then `B v x - (ω e - s) ≤ B' v x ≤ B v x`; and a ray `k ∈ rays ω' v` that avoids `e` is also a ray of `ω`, with
`B_k v x ≤ B'_k v x` for the Busemann functions of `k` in `ω`, `ω'`. Proof: `T_old(v,h_m) - T_new(v,h_m) = d` for
large `m` while `T_old(x,·) - d ≤ T_new(x,·) ≤ T_old(x,·)`; for `k` avoiding `e`, `T(v,k_m)` is unchanged and
`T_old(x,k_m) ≥ T_new(x,k_m)`. -/
theorem lowerEdge_busemann_bounds_proof {ω : Config} {v : ℤ × ℤ} {e : Edge} {s : ℝ≥0} (hs : s ≤ ω e) :
    (∀ h ∈ rays ω v, RayUsesEdge h e → ∀ B B' : ℤ × ℤ → ℤ × ℤ → ℝ, IsBusemann ω h B →
      IsBusemann (lowerEdge ω e s) h B' → ∀ x, B v x - ((ω e : ℝ) - s) ≤ B' v x ∧ B' v x ≤ B v x) ∧
    (∀ k ∈ rays (lowerEdge ω e s) v, ¬ RayUsesEdge k e → k ∈ rays ω v ∧
      ∀ B B' : ℤ × ℤ → ℤ × ℤ → ℝ, IsBusemann ω k B → IsBusemann (lowerEdge ω e s) k B' →
        ∀ x, B v x ≤ B' v x) := by
  constructor
  · intro h hh ⟨k0, hk0⟩ B B' hB hB' x
    have hTv : ∀ m, k0 < m → (passageTime (lowerEdge ω e s) v (h m) : ℝ) =
        passageTime ω v (h m) - ((ω e : ℝ) - s) := by
      intro m hm
      obtain ⟨p, hp, hlen, hag⟩ := R418.Trap.exists_walk_of_ray hh m
      have hmem : (e : Sym2 (ℤ × ℤ)) ∈ p.edges := by
        rw [← hk0, ← hag k0 hm.le, ← hag (k0 + 1) hm]
        exact Transfer.edge_mem_of_getVert p (by omega)
      have hcount : 1 ≤ p.edges.count (e : Sym2 (ℤ × ℤ)) := List.count_pos_iff.2 hmem
      have hc := fusLow_cost (ω := ω) (e := e) (s := s) p
      have hd := fusLow_sub_nonneg hs
      have hcnt : (1 : ℝ) ≤ (p.edges.count (e : Sym2 (ℤ × ℤ)) : ℝ) := by exact_mod_cast hcount
      have hgeo : (walkCost ω p : ℝ) = passageTime ω v (h m) := by rw [hp]
      have hle : (passageTime (lowerEdge ω e s) v (h m) : ℝ) ≤
          walkCost (lowerEdge ω e s) p := by
        exact_mod_cast Glue.passageTime_le _ p
      have := fusLow_T_ge hs v (h m)
      nlinarith
    have hd := fusLow_sub_nonneg hs
    refine ⟨le_of_tendsto_of_tendsto ((hB v x).sub_const _) (hB' v x) ?_,
      le_of_tendsto_of_tendsto (hB' v x) (hB v x) ?_⟩
    · refine eventually_atTop.2 ⟨k0 + 1, fun m hm => ?_⟩
      have h1 := hTv m hm
      have h2 := fusLow_T_le hs x (h m)
      have h3 := fusLow_T_ge hs x (h m)
      have h4 : ((passageTime (lowerEdge ω e s) x (h m) : ℝ)) ≤ passageTime ω x (h m) := by
        exact_mod_cast h2
      simp only
      linarith
    · refine eventually_atTop.2 ⟨k0 + 1, fun m hm => ?_⟩
      have h1 := hTv m hm
      have h3 := fusLow_T_ge hs x (h m)
      simp only
      linarith
  · intro k hk hnot
    refine ⟨fusLow_mem_rays_of_avoid hs hk hnot, fun B B' hB hB' x => ?_⟩
    have hTv : ∀ m, passageTime (lowerEdge ω e s) v (k m) = passageTime ω v (k m) := by
      intro m
      obtain ⟨p, hp, hlen, hag⟩ := R418.Trap.exists_walk_of_ray hk m
      have hnm := fusLow_not_mem_edges p (fun i hi => hag i (hlen ▸ hi)) hnot
      have hc := fusLow_cost (ω := ω) (e := e) (s := s) p
      rw [List.count_eq_zero_of_not_mem hnm] at hc
      have hle := fusLow_T_le hs v (k m)
      have hgeo : walkCost (lowerEdge ω e s) p = passageTime (lowerEdge ω e s) v (k m) := hp
      have h5 : passageTime ω v (k m) ≤ walkCost ω p := Glue.passageTime_le ω p
      have h6 : (passageTime ω v (k m) : ℝ) ≤ walkCost ω p := by exact_mod_cast h5
      refine le_antisymm hle ?_
      have : (walkCost ω p : ℝ) = passageTime (lowerEdge ω e s) v (k m) := by
        rw [hc, hgeo]; simp
      have : (passageTime ω v (k m) : ℝ) ≤ passageTime (lowerEdge ω e s) v (k m) := by linarith
      exact_mod_cast this
    refine le_of_tendsto_of_tendsto (hB v x) (hB' v x) (Eventually.of_forall fun m => ?_)
    have h2 := fusLow_T_le hs x (k m)
    have h4 : ((passageTime (lowerEdge ω e s) x (k m) : ℝ)) ≤ passageTime ω x (k m) := by
      exact_mod_cast h2
    simp only
    rw [hTv m]
    linarith

theorem fusLow_connectorRay_len {x : ℤ × ℤ} {π : List (ℤ × ℤ)} {h : ℕ → ℤ × ℤ} {q : ℕ}
    (hlast : (x :: π).getLast (List.cons_ne_nil _ _) = h q) :
    connectorRay x π h q π.length = h q := by
  unfold connectorRay
  by_cases h0 : π.length = 0
  · have : π = [] := List.length_eq_zero_iff.1 h0
    subst this
    simpa using hlast
  · have hne : π ≠ [] := fun h' => h0 (by simp [h'])
    rw [dite_eq_right h0, dite_eq_left le_rfl, ← hlast, List.getLast_cons hne, List.getLast_eq_getElem]

theorem fusLow_connectorRay_uses {x : ℤ × ℤ} {π : List (ℤ × ℤ)} {h : ℕ → ℤ × ℤ} {q j : ℕ}
    (hlast : (x :: π).getLast (List.cons_ne_nil _ _) = h q) (hqj : q ≤ j) :
    s(connectorRay x π h q (π.length + (j - q)), connectorRay x π h q (π.length + (j - q) + 1)) =
      s(h j, h (j + 1)) := by
  have h2 : connectorRay x π h q (π.length + (j - q) + 1) = h (j + 1) := by
    unfold connectorRay
    rw [dite_eq_right (by omega), dite_eq_right (by omega)]
    congr 1; omega
  rw [h2]
  congr 1
  by_cases hjq : j = q
  · subst hjq
    simpa using fusLow_connectorRay_len hlast
  · unfold connectorRay
    rw [dite_eq_right (by omega), dite_eq_right (by omega)]
    congr 1; omega

/-- **Lowering an edge, first half**: lowering the weight of an edge `e`
on a ray `h` from `v` (to `s ∈ (0, ω e]`) preserves `h` as a ray, and, if `e` occurs on `h` at an index `j` not
before the end `q` of every connector, preserves membership of `h` in `S(ω, v, Q, C)`. Proof: a lowered walk loses
at most the lowering per use of `e` (loops removed), a segment of `h` or of a connector ray that contains `e` loses
exactly the lowering, and every other segment is a subsegment of a longer one containing `e`. -/
theorem lowerEdge_preserves_fusionClass_proof {ω : Config} (hω : IsMetricConfig ω) {v : ℤ × ℤ}
    {Q : List (ℤ × ℤ)} {C : List Connector} {h : ℕ → ℤ × ℤ} (hh : h ∈ fusionClass ω v Q C)
    {e : Edge} {j : ℕ} (hj : s(h j, h (j + 1)) = (e : Sym2 (ℤ × ℤ))) (hq : ∀ c ∈ C, c.2.2 ≤ j)
    {s : ℝ≥0} (hs : s ≤ ω e) :
    h ∈ fusionClass (lowerEdge ω e s) v Q C := by
  obtain ⟨⟨hhr, hpre⟩, hconn⟩ := hh
  refine ⟨⟨?_, hpre⟩, fun c hc => ?_⟩
  · rw [fusLow_lowerEdge_eq]; exact Transfer.mem_rays_update_of_edge hω hs hhr hj
  · obtain ⟨hlast, hray⟩ := hconn c hc
    refine ⟨hlast, ?_⟩
    rw [fusLow_lowerEdge_eq]
    exact Transfer.mem_rays_update_of_edge hω hs hray
      (i := c.2.1.length + (j - c.2.2)) ((fusLow_connectorRay_uses hlast (hq c hc)).trans hj)

/-- **Lowering preserves boundary rays, slope part**: deterministic. If `g` is a ray from
`0` in both `ω` and `ω' = lowerEdge ω e s` (`s ≤ ω e`) and its Busemann function in `ω` is asymptotically linear to
`a`, then so is its Busemann function in `ω'`. Proof: the limits `T(x,g_k) - T(0,g_k)` exist (monotone, bounded),
and `B'(0,y)` differs from `B(0,y)` by at most `ω e - s`. -/
theorem busemannLinearTo_lowerEdge_proof {ω : Config} {e : Edge} {s : ℝ≥0} (hs : s ≤ ω e) {g : ℕ → ℤ × ℤ}
    {a : Plane →L[ℝ] ℝ} (hg' : g ∈ rays (lowerEdge ω e s) 0)
    (hlin : BusemannLinearTo ω g a) : BusemannLinearTo (lowerEdge ω e s) g a := by
  obtain ⟨B, hB, hlim⟩ := hlin
  obtain ⟨B', hB'⟩ := R418.exists_isBusemann (lowerEdge ω e s) hg'.2
  refine ⟨B', hB', ?_⟩
  set d : ℝ := (ω e : ℝ) - s with hd
  have hd0 := fusLow_sub_nonneg hs
  have hdiff : ∀ y, |B' 0 y - B 0 y| ≤ d := by
    intro y
    have hbd : ∀ k, |((passageTime (lowerEdge ω e s) 0 (g k) : ℝ) - passageTime (lowerEdge ω e s) y (g k)) -
        ((passageTime ω 0 (g k) : ℝ) - passageTime ω y (g k))| ≤ d := by
      intro k
      have a1 := fusLow_T_le hs 0 (g k)
      have a2 := fusLow_T_le hs y (g k)
      have a3 := fusLow_T_ge hs 0 (g k)
      have a4 := fusLow_T_ge hs y (g k)
      have a1' : (passageTime (lowerEdge ω e s) 0 (g k) : ℝ) ≤ passageTime ω 0 (g k) := by exact_mod_cast a1
      have a2' : (passageTime (lowerEdge ω e s) y (g k) : ℝ) ≤ passageTime ω y (g k) := by exact_mod_cast a2
      rw [abs_le]; constructor <;> linarith
    have := (hB' 0 y).sub (hB 0 y)
    exact le_of_tendsto ((continuous_abs.tendsto _).comp this) (Eventually.of_forall fun k => hbd k)
  have hnorm := Shape.tendsto_norm_toPlane_cofinite
  have hsmall : Tendsto (fun y : ℤ × ℤ => d / ‖toPlane y‖) cofinite (𝓝 0) :=
    tendsto_const_nhds.div_atTop hnorm
  have hup : Tendsto (fun y : ℤ × ℤ => |B 0 y - a (toPlane y)| / ‖toPlane y‖ + d / ‖toPlane y‖)
      cofinite (𝓝 0) := by simpa using hlim.add hsmall
  refine squeeze_zero' (Eventually.of_forall fun y => by positivity) ?_ hup
  filter_upwards [tendsto_atTop.1 hnorm 1] with y hy
  have hpos : 0 < ‖toPlane y‖ := by linarith
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ hpos.le
  have := hdiff y
  have h3 : |B' 0 y - a (toPlane y)| ≤ |B' 0 y - B 0 y| + |B 0 y - a (toPlane y)| :=
    abs_sub_le _ _ _
  linarith

/-- **Pull-back of the output**: deterministic. Let `ω' = lowerEdge ω e s`
with `s ≤ ω e`, `c` a connector with source `x`, `h'` a member of `S(ω', v, Q, c :: C)`, and suppose `h'` and all
the connector rays `connectorRay c'.1 c'.2.1 h' c'.2.2` (`c' ∈ c :: C`) avoid `e` (these are the `N = 2 + |C|`
source rays). Then `h' ∈ S(ω, v, Q, c :: C) ⊆ S(ω, v, Q, C)` and the ray `connectorRay x c.2.1 h' c.2.2 ∈ rays ω x`
coalesces with `h'`; in particular `FusionFailure ω v Q C x` is false. Proof: rays avoiding `e` that are geodesic after
lowering are geodesic before (`T_old ≥ T_new` and equal along a path avoiding `e`). -/
theorem fusionClass_pullback_proof {ω : Config} {e : Edge} {s : ℝ≥0} (hs : s ≤ ω e) {v : ℤ × ℤ}
    {Q : List (ℤ × ℤ)} {C : List Connector} {c : Connector} {h' : ℕ → ℤ × ℤ}
    (hh' : h' ∈ fusionClass (lowerEdge ω e s) v Q (c :: C)) (havoid : ¬ RayUsesEdge h' e)
    (hconn : ∀ c' ∈ c :: C, ¬ RayUsesEdge (connectorRay c'.1 c'.2.1 h' c'.2.2) e) :
    h' ∈ fusionClass ω v Q (c :: C) ∧ (∃ ρ ∈ rays ω c.1, Coalesce ρ h') ∧ ¬ FusionFailure ω v Q C c.1 := by
  obtain ⟨⟨hhr, hpre⟩, hok⟩ := hh'
  have hmem : h' ∈ fusionClass ω v Q (c :: C) := by
    refine ⟨⟨fusLow_mem_rays_of_avoid hs hhr havoid, hpre⟩, fun c' hc' => ?_⟩
    obtain ⟨hlast, hray⟩ := hok c' hc'
    exact ⟨hlast, fusLow_mem_rays_of_avoid hs hray (hconn c' hc')⟩
  have hρ : connectorRay c.1 c.2.1 h' c.2.2 ∈ rays ω c.1 :=
    (hmem.2 c List.mem_cons_self).2
  have hco : Coalesce (connectorRay c.1 c.2.1 h' c.2.2) h' := by
    refine ⟨c.2.1.length + 1, c.2.2 + 1, fun k => ?_⟩
    unfold connectorRay
    rw [dite_eq_right (by omega), dite_eq_right (by omega)]
    congr 1; omega
  refine ⟨hmem, ⟨_, hρ, hco⟩, fun hf => ?_⟩
  exact hf.2 h' ⟨hmem.1, fun c' hc' => hmem.2 c' (List.mem_cons_of_mem _ hc')⟩ _ hρ hco

end AhlbergHoffman.A2.PartD
