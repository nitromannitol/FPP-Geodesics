/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.Coalesce
public import AhlbergHoffman.A2.PartE.Core
public import AhlbergHoffman.A2.PartE.Core.CappedFusion
public import AhlbergHoffman.A2.PartE.Route.FusionCore
public import AhlbergHoffman.A2.PartD.Route.FusionOutputExt

/-!
# Borel structure of the capped fusion classes

Proofs of the Borel structure of the capped fusion classes (the first part of the fusion proposition, with caps).
The proofs are those of the
corresponding results for the uncapped classes in `PartD` (`PartD/Route/FusionOutputExt.lean`, `FusionOutputAux.lean`, `FusionFailureBorel.lean`) with the caps
`q_g^v(x) ≤ c_x` added: for `g ∈ rays ω v` a cap is the closed condition `∀ m, T(v, g_m) - T(x, g_m) ≤ c_x`, and
each of its finite-depth approximations reads one coordinate of `g`.

* `measurableSet_cappedClass_prefix_route`: the level-`N` relaxation `capBorel_approx` of membership in the
  class (the relaxation `PartD.fusionApprox` of the cylinder and the connectors, with the caps at the indices `k ≤ N`)
  reads finitely many coordinates, is compactly consistent, and has the class as the conjunction over all levels; the
  event of a prefix is a countable intersection of countable unions of measurable events;
* `exists_borel_lexLeast_cappedClass_route`: the generic selection `PartD.exists_lexSel` from the previous item and the
  closedness of the class (`isCompact_cappedClass_route`);
* `measurableSet_cappedFailure_route`: the failure event is the nonemptiness of the class intersected with the
  countably many complements of the nonemptiness events of the one-connector extensions (`cappedFailure_iff_route`).
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal NNReal

namespace AhlbergHoffman.A2.PartE

open PartB.CornerFlux PartB.CornerFlux.Contour PartD

/-! ### The level-`N` relaxation of the capped class -/

/-- Level-`N` relaxation of membership in the capped class with prefix `s` below `n`: the relaxation `fusionApprox`
of the cylinder and the connectors, and the caps at the indices `k ≤ N`. -/
private def capBorel_approx (v : Vertex) (Q : List Vertex) (caps : List (Vertex × ℚ)) (C : List Connector)
    (s : Ray) (n N : ℕ) (ω : Config) (h : Ray) : Prop :=
  fusionApprox v Q C s n N ω h ∧
    ∀ p ∈ caps, ∀ k ≤ N, (passageTime ω v (h k) : ℝ) - passageTime ω p.1 (h k) ≤ (p.2 : ℝ)

private theorem capBorel_approx_mono {v : Vertex} {Q : List Vertex} {caps : List (Vertex × ℚ)}
    {C : List Connector} {s : Ray} {n N N' : ℕ} {ω : Config} {h : Ray} (hN : N ≤ N')
    (hR : capBorel_approx v Q caps C s n N' ω h) : capBorel_approx v Q caps C s n N ω h :=
  ⟨fusionApprox_mono hN hR.1, fun p hp k hk => hR.2 p hp k (hk.trans hN)⟩

private theorem capBorel_approx_congr {v : Vertex} {Q : List Vertex} {caps : List (Vertex × ℚ)}
    {C : List Connector} {s : Ray} {n N : ℕ} {ω : Config} {h h' : Ray}
    (hagree : ∀ i ≤ fusionLevel Q C n N, h i = h' i) (hR : capBorel_approx v Q caps C s n N ω h) :
    capBorel_approx v Q caps C s n N ω h' := by
  have hNle : N ≤ fusionLevel Q C n N := by unfold fusionLevel; omega
  refine ⟨fusionApprox_congr hagree hR.1, fun p hp k hk => ?_⟩
  rw [← hagree k (hk.trans hNle)]
  exact hR.2 p hp k hk

/-- For a ray of `rays ω v` the caps are the closed conditions on its coordinates. -/
private theorem capBorel_capOK_iff {ω : Config} {v : Vertex} {h : Ray} (hh : h ∈ rays ω v)
    (caps : List (Vertex × ℚ)) :
    CapOK ω v h caps ↔ ∀ p ∈ caps, ∀ m : ℕ,
      (passageTime ω v (h m) : ℝ) - passageTime ω p.1 (h m) ≤ (p.2 : ℝ) := by
  constructor
  · intro hc p hp m
    exact (le_rayBusemann hh m).trans (hc hh p hp)
  · intro hc _ p hp
    exact ciSup_le fun m => hc p hp m

/-- The conjunction of the levels is membership in the capped class with the prescribed prefix. -/
private theorem capBorel_forall_approx_iff (v : Vertex) (Q : List Vertex) (caps : List (Vertex × ℚ))
    (C : List Connector) (s : Ray) (n : ℕ) (ω : Config) (h : Ray) :
    (∀ N, capBorel_approx v Q caps C s n N ω h) ↔
      h ∈ cappedClass ω v Q caps C ∧ ∀ i < n, h i = s i := by
  constructor
  · intro hR
    obtain ⟨hF, hs⟩ := (forall_fusionApprox_iff v Q C s n ω h).1 fun N => (hR N).1
    exact ⟨⟨hF, (capBorel_capOK_iff hF.1.1 caps).2 fun p hp m => (hR m).2 p hp m le_rfl⟩, hs⟩
  · rintro ⟨hF, hs⟩ N
    refine ⟨(forall_fusionApprox_iff v Q C s n ω h).2 ⟨hF.1, hs⟩ N, fun p hp k _ => ?_⟩
    exact (capBorel_capOK_iff hF.1.1.1 caps).1 hF.2 p hp k

/-- Compactness: if every level is satisfiable then some path satisfies all levels. -/
private theorem capBorel_exists_forall_approx (v : Vertex) (Q : List Vertex) (caps : List (Vertex × ℚ))
    (C : List Connector) (s : Ray) (n : ℕ) (ω : Config)
    (hex : ∀ N, ∃ h, capBorel_approx v Q caps C s n N ω h) :
    ∃ g, ∀ N, capBorel_approx v Q caps C s n N ω g := by
  classical
  choose h hh using hex
  let G : ℕ → ℕ → ℤ × ℤ := fun N i => h N (min i (fusionLevel Q C n N))
  have hGagree : ∀ N, ∀ i ≤ fusionLevel Q C n N, h N i = G N i := fun N i hi => by
    simp [G, min_eq_left hi]
  have hGR : ∀ N, capBorel_approx v Q caps C s n N ω (G N) := fun N =>
    capBorel_approx_congr (hGagree N) (hh N)
  have hGbox : ∀ N, G N ∈ R418.Trap.pathBox v := by
    intro N
    obtain ⟨⟨⟨z, w, hg, hl, hm⟩, -⟩, -⟩ := hGR N
    have hM : ∀ i ≤ fusionLevel Q C n N, w.getVert i = G N i := fun i hi => hm i hi
    refine R418.Trap.mem_pathBox ?_ fun k => ?_
    · rw [← hM 0 (Nat.zero_le _)]; simp
    · by_cases hk : k < fusionLevel Q C n N
      · right
        rw [← hM k hk.le, ← hM (k + 1) hk]
        exact w.adj_getVert_succ (by omega)
      · left
        simp only [G]
        rw [min_eq_right (by omega), min_eq_right (by omega)]
  obtain ⟨g, -, φ, hφ, hconv⟩ := R418.Trap.isCompact_pathBox v |>.tendsto_subseq hGbox
  have hφtop : Tendsto φ atTop atTop := hφ.tendsto_atTop
  refine ⟨g, fun N => ?_⟩
  have hag : ∀ᶠ j in atTop, R418.Trap.Agree (fusionLevel Q C n N) (G (φ j)) g :=
    hconv.eventually (R418.Trap.agree_mem_nhds g _)
  obtain ⟨j, hj1, hj2⟩ := (hag.and (hφtop.eventually_ge_atTop N)).exists
  exact capBorel_approx_congr (fun i hi => hj1 i hi) (capBorel_approx_mono hj2 (hGR (φ j)))

/-- The level-`N` relaxation at a fixed path is a measurable event. -/
private theorem capBorel_measurableSet_approx (v : Vertex) (Q : List Vertex) (caps : List (Vertex × ℚ))
    (C : List Connector) (s : Ray) (n N : ℕ) (h : Ray) :
    MeasurableSet {ω : Config | capBorel_approx v Q caps C s n N ω h} := by
  have hcap : MeasurableSet {ω : Config | ∀ p ∈ caps, ∀ k ≤ N,
      (passageTime ω v (h k) : ℝ) - passageTime ω p.1 (h k) ≤ (p.2 : ℝ)} := by
    have : {ω : Config | ∀ p ∈ caps, ∀ k ≤ N,
        (passageTime ω v (h k) : ℝ) - passageTime ω p.1 (h k) ≤ (p.2 : ℝ)} =
        ⋂ p ∈ {p | p ∈ caps}, ⋂ k ∈ Set.Iic N,
          {ω : Config | (passageTime ω v (h k) : ℝ) - passageTime ω p.1 (h k) ≤ (p.2 : ℝ)} := by
      ext ω; simp
    rw [this]
    refine MeasurableSet.biInter caps.finite_toSet.countable fun p _ =>
      MeasurableSet.biInter (Set.to_countable _) fun k _ => ?_
    exact measurableSet_le ((Shape.measurable_passageTime_real v (h k)).sub
      (Shape.measurable_passageTime_real p.1 (h k))) measurable_const
  exact (measurableSet_fusionApprox v Q C s n N h).inter hcap

/-! ### The three route theorems -/

theorem measurableSet_cappedClass_prefix_route (v : Vertex) (Q : List Vertex) (caps : List (Vertex × ℚ))
    (C : List Connector) (s : Ray) (n : ℕ) :
    MeasurableSet {ω : Config | ∃ h ∈ cappedClass ω v Q caps C, ∀ i < n, h i = s i} := by
  classical
  have hiff : ∀ ω : Config, (∃ h ∈ cappedClass ω v Q caps C, ∀ i < n, h i = s i) ↔
      ∀ N, ∃ q : Fin (fusionLevel Q C n N + 1) → ℤ × ℤ,
        capBorel_approx v Q caps C s n N ω
          (fun i => if hi : i < fusionLevel Q C n N + 1 then q ⟨i, hi⟩ else 0) := by
    intro ω
    constructor
    · rintro ⟨h, hh, hs⟩ N
      have := (capBorel_forall_approx_iff v Q caps C s n ω h).2 ⟨hh, hs⟩ N
      refine ⟨fun i => h i, capBorel_approx_congr (fun i hi => ?_) this⟩
      simp [Nat.lt_succ_of_le hi]
    · intro hq
      obtain ⟨g, hg⟩ := capBorel_exists_forall_approx v Q caps C s n ω fun N => by
        obtain ⟨q, hq⟩ := hq N
        exact ⟨_, hq⟩
      obtain ⟨hg1, hg2⟩ := (capBorel_forall_approx_iff v Q caps C s n ω g).1 hg
      exact ⟨g, hg1, hg2⟩
  have : {ω : Config | ∃ h ∈ cappedClass ω v Q caps C, ∀ i < n, h i = s i} =
      ⋂ N, ⋃ q : Fin (fusionLevel Q C n N + 1) → ℤ × ℤ,
        {ω : Config | capBorel_approx v Q caps C s n N ω
          (fun i => if hi : i < fusionLevel Q C n N + 1 then q ⟨i, hi⟩ else 0)} := by
    ext ω; simp only [mem_ofPred_eq, mem_iInter, mem_iUnion]; exact hiff ω
  rw [this]
  exact MeasurableSet.iInter fun N => MeasurableSet.iUnion fun q =>
    capBorel_measurableSet_approx _ _ _ _ _ _ _ _

/-- A set of rays closed under prefix limits contains every ray all of whose prefixes extend to members. -/
private theorem capBorel_mem_of_prefix {S : Set Ray} (hS : IsClosed S) {g : Ray}
    (hg : ∀ n, ∃ h ∈ S, ∀ i < n, h i = g i) : g ∈ S := by
  choose f hfS hfg using hg
  refine hS.mem_of_tendsto (f := f) (b := atTop) ?_ (Eventually.of_forall hfS)
  refine tendsto_pi_nhds.2 fun i => ?_
  exact (tendsto_const_nhds (x := g i)).congr'
    (eventually_atTop.2 ⟨i + 1, fun m hm => (hfg m i (by omega)).symm⟩)

theorem exists_borel_lexLeast_cappedClass_route (v : Vertex) (Q : List Vertex) (caps : List (Vertex × ℚ))
    (C : List Connector) :
    ∃ sel : Config → Ray, (∀ k, Measurable fun ω => sel ω k) ∧
      ∀ ω, (cappedClass ω v Q caps C).Nonempty →
        sel ω ∈ cappedClass ω v Q caps C ∧ ∀ g ∈ cappedClass ω v Q caps C, LexLE (sel ω) g :=
  exists_lexSel (fun ω => cappedClass ω v Q caps C)
    (fun s n => measurableSet_cappedClass_prefix_route v Q caps C s n)
    (fun ω _ hg => capBorel_mem_of_prefix (isCompact_cappedClass_route ω v Q caps C).isClosed hg)

/-- The nonemptiness test of the capped class is Borel (the prefix event for `n = 0`). -/
private theorem capBorel_measurableSet_nonempty (v : Vertex) (Q : List Vertex) (caps : List (Vertex × ℚ))
    (C : List Connector) :
    MeasurableSet {ω : Config | (cappedClass ω v Q caps C).Nonempty} := by
  have h := measurableSet_cappedClass_prefix_route v Q caps C (fun _ => (0, 0)) 0
  simpa only [Set.Nonempty, Nat.not_lt_zero, false_imp_iff, implies_true, and_true] using h

theorem measurableSet_cappedFailure_route (v : Vertex) (Q : List Vertex) (caps : List (Vertex × ℚ))
    (C : List Connector) (x : Vertex) : MeasurableSet {ω : Config | CappedFailure ω v Q caps C x} := by
  have : {ω : Config | CappedFailure ω v Q caps C x} =
      {ω : Config | (cappedClass ω v Q caps C).Nonempty} ∩
        ⋂ c : Connector, ⋂ (_ : c.1 = x),
          {ω : Config | (cappedClass ω v Q caps (c :: C)).Nonempty}ᶜ := by
    ext ω
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_compl_iff, cappedFailure_iff_route,
      Set.not_nonempty_iff_eq_empty]
  rw [this]
  exact (capBorel_measurableSet_nonempty v Q caps C).inter
    (MeasurableSet.iInter fun c => MeasurableSet.iInter fun _ =>
      (capBorel_measurableSet_nonempty v Q caps (c :: C)).compl)

end AhlbergHoffman.A2.PartE
