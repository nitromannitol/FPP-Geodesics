/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.Coalesce
public import AhlbergHoffman.A2.Core
public import AhlbergHoffman.A2.PartE.Core
public import AhlbergHoffman.A2.PartE.Core.CappedFusion
public import AhlbergHoffman.A2.PartE.Route.Bridge
public import AhlbergHoffman.A2.PartD.Route.FusionClass
public import AhlbergHoffman.A2.PartD.Route.FusionLowering
public import AhlbergHoffman.A2.PartD.Route.FusionRoute.Connectors
public import AhlbergHoffman.A2.PartB.TransferAux.Stabilize

/-!
# Proofs for the deterministic core of the capped fusion classes

These concern the first part of the fusion proposition, with caps. The uncapped version for `PartD.fusionClass` is proved in `PartD`; the capped class `PartE.cappedClass` adds the closed conditions
`q_g^v(x) ≤ c_x`, and lowering an edge of the selected ray does not increase `q`, which is the Busemann
comparison of `lowerEdge_busemann_bounds_proof` transferred to `rayBusemann` by
`rayBusemann_eq_limBusemann`.

* `isCompact_cappedClass_route`: the capped class is compact (`fusionClass` meets a closed set);
* `cappedFailure_iff_route`: the failure event is the nonemptiness of the class with empty one-connector extensions;
* `lowerEdge_preserves_cappedClass_route`: lowering an edge of the selected ray keeps it in the class;
* `cappedClass_pullback_route`: a member of the lowered class avoiding the lowered edge is a member of the class,
  with a coalescing ray from the connector source, and refutes failure of the shorter class;
* `cappedFusion_lowering_core_route`: the forcing and pull-back conclusions needed for the resampling count.
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal NNReal

namespace AhlbergHoffman.A2.PartE

open PartB.CornerFlux PartB.CornerFlux.Contour PartD

/-! ### The Busemann comparison for a lowered edge -/

/-- Lowering an edge of a ray does not increase `q`. -/
private theorem fusionCore_rayBusemann_lowerEdge_le {ω : Config} {v : Vertex} {e : Edge} {s : ℝ≥0}
    (hs : s ≤ ω e) {h : Ray} (hh : h ∈ rays ω v) (hh' : h ∈ rays (lowerEdge ω e s) v)
    (hu : RayUsesEdge h e) (x : Vertex) :
    rayBusemann (lowerEdge ω e s) h v x hh' ≤ rayBusemann ω h v x hh := by
  have := ((lowerEdge_busemann_bounds_proof hs).1 h hh hu (limBusemann ω h)
    (limBusemann (lowerEdge ω e s) h) (isBusemann_limBusemann hh.2) (isBusemann_limBusemann hh'.2) x).2
  rw [rayBusemann_eq_limBusemann x hh, rayBusemann_eq_limBusemann x hh']
  exact this

/-- A ray avoiding the lowered edge has `q_old ≤ q_new`. -/
private theorem fusionCore_rayBusemann_le_lowerEdge {ω : Config} {v : Vertex} {e : Edge} {s : ℝ≥0}
    (hs : s ≤ ω e) {k : Ray} (hk' : k ∈ rays (lowerEdge ω e s) v) (hav : ¬ RayUsesEdge k e) (x : Vertex) :
    ∃ hk : k ∈ rays ω v, rayBusemann ω k v x hk ≤ rayBusemann (lowerEdge ω e s) k v x hk' := by
  obtain ⟨hk, hB⟩ := (lowerEdge_busemann_bounds_proof hs).2 k hk' hav
  refine ⟨hk, ?_⟩
  rw [rayBusemann_eq_limBusemann x hk, rayBusemann_eq_limBusemann x hk']
  exact hB (limBusemann ω k) (limBusemann (lowerEdge ω e s) k) (isBusemann_limBusemann hk.2)
    (isBusemann_limBusemann hk'.2) x

/-- The caps of a ray of `rays ω v` as closed conditions on its coordinates. -/
private theorem fusionCore_capOK_iff {ω : Config} {v : Vertex} {h : Ray} (hh : h ∈ rays ω v)
    (caps : List (Vertex × ℚ)) :
    CapOK ω v h caps ↔ ∀ p ∈ caps, ∀ m : ℕ,
      (passageTime ω v (h m) : ℝ) - passageTime ω p.1 (h m) ≤ (p.2 : ℝ) := by
  constructor
  · intro hc p hp m
    exact (le_rayBusemann hh m).trans (hc hh p hp)
  · intro hc _ p hp
    exact ciSup_le fun m => hc p hp m

/-! ### The five route theorems -/

theorem isCompact_cappedClass_route (ω : Config) (v : Vertex) (Q : List Vertex) (caps : List (Vertex × ℚ))
    (C : List Connector) : IsCompact (cappedClass ω v Q caps C) := by
  have hcl : IsClosed {h : Ray | ∀ p ∈ caps, ∀ m : ℕ,
      (passageTime ω v (h m) : ℝ) - passageTime ω p.1 (h m) ≤ (p.2 : ℝ)} := by
    have : {h : Ray | ∀ p ∈ caps, ∀ m : ℕ,
        (passageTime ω v (h m) : ℝ) - passageTime ω p.1 (h m) ≤ (p.2 : ℝ)} =
        ⋂ p ∈ caps, ⋂ m : ℕ, (fun h : Ray => h m) ⁻¹'
          {y : Vertex | (passageTime ω v y : ℝ) - passageTime ω p.1 y ≤ (p.2 : ℝ)} := by
      ext h; simp
    rw [this]
    exact isClosed_biInter fun p _ => isClosed_iInter fun m =>
      (isClosed_discrete _).preimage (continuous_apply m)
  have heq : cappedClass ω v Q caps C = fusionClass ω v Q C ∩ {h : Ray | ∀ p ∈ caps, ∀ m : ℕ,
      (passageTime ω v (h m) : ℝ) - passageTime ω p.1 (h m) ≤ (p.2 : ℝ)} := by
    ext h
    constructor
    · rintro ⟨hF, hc⟩
      exact ⟨hF, (fusionCore_capOK_iff hF.1.1 caps).1 hc⟩
    · rintro ⟨hF, hc⟩
      exact ⟨hF, (fusionCore_capOK_iff hF.1.1 caps).2 hc⟩
  rw [heq]
  exact (isCompact_fusionClass_proof ω v Q C).inter_right hcl

theorem cappedFailure_iff_route {ω : Config} {v : Vertex} {Q : List Vertex} {caps : List (Vertex × ℚ)}
    {C : List Connector} {x : Vertex} :
    CappedFailure ω v Q caps C x ↔ (cappedClass ω v Q caps C).Nonempty ∧
      ∀ c : Connector, c.1 = x → cappedClass ω v Q caps (c :: C) = ∅ := by
  constructor
  · rintro ⟨hne, hf⟩
    refine ⟨hne, fun c hcx => Set.eq_empty_iff_forall_notMem.2 fun g hg => ?_⟩
    have hgC : g ∈ cappedClass ω v Q caps C :=
      ⟨⟨hg.1.1, fun c' hc' => hg.1.2 c' (List.mem_cons_of_mem c hc')⟩, hg.2⟩
    have hρ := (hg.1.2 c List.mem_cons_self).2
    rw [hcx] at hρ
    exact hf g hgC _ hρ (coalesce_connectorRay _ _ _ _)
  · rintro ⟨hne, hf⟩
    refine ⟨hne, fun g hg ρ hρ hc => ?_⟩
    obtain ⟨c, hcx, hcg⟩ := exists_connectorOK_of_coalesce hρ hc
    have hmem : g ∈ cappedClass ω v Q caps (c :: C) := by
      refine ⟨⟨hg.1.1, fun c' hc' => ?_⟩, hg.2⟩
      rcases List.mem_cons.1 hc' with rfl | hc'
      · exact hcg
      · exact hg.1.2 c' hc'
    rw [hf c hcx] at hmem
    exact hmem

theorem lowerEdge_preserves_cappedClass_route {ω : Config} (hω : IsMetricConfig ω) {v : Vertex}
    {Q : List Vertex} {caps : List (Vertex × ℚ)} {C : List Connector} {h : Ray}
    (hh : h ∈ cappedClass ω v Q caps C) {e : Edge} {j : ℕ} (hj : s(h j, h (j + 1)) = (e : Sym2 (ℤ × ℤ)))
    (hq : ∀ c ∈ C, c.2.2 ≤ j) {s : ℝ≥0} (hs : s ≤ ω e) :
    h ∈ cappedClass (lowerEdge ω e s) v Q caps C := by
  have h1 := lowerEdge_preserves_fusionClass_proof hω hh.1 hj hq hs
  refine ⟨h1, fun hh' p hp => ?_⟩
  exact (fusionCore_rayBusemann_lowerEdge_le hs hh.1.1.1 hh' ⟨j, hj⟩ p.1).trans (hh.2 hh.1.1.1 p hp)

theorem cappedClass_pullback_route {ω : Config} {e : Edge} {s : ℝ≥0} (hs : s ≤ ω e) {v : Vertex}
    {Q : List Vertex} {caps : List (Vertex × ℚ)} {C : List Connector} {c : Connector} {h' : Ray}
    (hh' : h' ∈ cappedClass (lowerEdge ω e s) v Q caps (c :: C)) (havoid : ¬ RayUsesEdge h' e)
    (hconn : ∀ c' ∈ c :: C, ¬ RayUsesEdge (connectorRay c'.1 c'.2.1 h' c'.2.2) e) :
    h' ∈ cappedClass ω v Q caps (c :: C) ∧ (∃ ρ ∈ rays ω c.1, Coalesce ρ h') ∧
      ¬ CappedFailure ω v Q caps C c.1 := by
  obtain ⟨hF, hcap⟩ := hh'
  obtain ⟨hmem, hρ, -⟩ := fusionClass_pullback_proof hs hF havoid hconn
  have hcapω : CapOK ω v h' caps := by
    intro hh p hp
    obtain ⟨hk, hle⟩ := fusionCore_rayBusemann_le_lowerEdge hs hF.1.1 havoid p.1
    exact hle.trans (hcap hF.1.1 p hp)
  have hmemω : h' ∈ cappedClass ω v Q caps (c :: C) := ⟨hmem, hcapω⟩
  refine ⟨hmemω, hρ, fun hf => ?_⟩
  obtain ⟨ρ, hρr, hco⟩ := hρ
  exact hf.2 h' ⟨⟨hmem.1, fun c' hc' => hmem.2 c' (List.mem_cons_of_mem _ hc')⟩, hcapω⟩ ρ hρr hco

theorem cappedFusion_lowering_core_route {ω : Config} (hω : IsMetricConfig ω) {v x : Vertex}
    {Q : List Vertex} {caps : List (Vertex × ℚ)} {C : List Connector}
    (hfail : CappedFailure ω v Q caps C x) {h : Ray} (hh : h ∈ cappedClass ω v Q caps C) {e : Edge}
    {s : ℝ≥0} {t δ : ℝ} (hδ : 0 < δ) (hheavy : t < (ω e : ℝ)) (hs : (s : ℝ) < t - δ)
    (hω' : IsMetricConfig (lowerEdge ω e s)) {N i : ℕ} (hNi : N ≤ i) (hqi : ∀ c ∈ C, c.2.2 ≤ i)
    (he : s(h i, h (i + 1)) = (e : Sym2 (ℤ × ℤ)))
    (hcut : ∀ z ∈ geoSet ω x (h N), passageTime ω v z < passageTime ω v (h i))
    (hex : ∀ J ≥ N, (passageTime ω x (h N) : ℝ) + passageTime ω (h N) (h J) -
      passageTime ω x (h J) < δ / 2) :
    ¬ CappedFailure (lowerEdge ω e s) v Q caps C x ∧
      (cappedClass (lowerEdge ω e s) v Q caps C).Nonempty ∧
      ∀ c : Connector, c.1 = x → ∀ h' ∈ cappedClass (lowerEdge ω e s) v Q caps (c :: C),
        RayUsesEdge h' e ∨ ∃ c' ∈ c :: C, RayUsesEdge (connectorRay c'.1 c'.2.1 h' c'.2.2) e := by
  classical
  have hsle : s ≤ ω e := by
    exact_mod_cast (by linarith only [hs, hheavy, hδ] : (s : ℝ) ≤ ω e)
  have hh' := lowerEdge_preserves_cappedClass_route hω hh he hqi hsle
  obtain ⟨ρ, hρ, hc, -⟩ := PartB.Transfer.eventually_forward_and_coalesce hω hδ hheavy hs
    hω' hh.1.1.1 hNi he hcut hex
  refine ⟨fun hf => hf.2 h hh' ρ hρ hc, ⟨h, hh'⟩, fun c hcx h' hh'' => ?_⟩
  by_contra hno
  push Not at hno
  have hp := (cappedClass_pullback_route hsle hh'' hno.1 hno.2).2.2
  rw [hcx] at hp
  exact hp hfail

end AhlbergHoffman.A2.PartE
