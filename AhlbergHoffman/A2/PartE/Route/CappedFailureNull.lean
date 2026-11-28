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
public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartD.Route.MetricEventMeasurable
public import AhlbergHoffman.A2.PartD.Route.FusionRoute.EdgeCount
public import AhlbergHoffman.A2.PartB.TransferAux.Lowering
public import AhlbergHoffman.A2.PartB.TransferAux.Output
public import AhlbergHoffman.A2.PartB.TransferAux.Resample.Probability
public import AhlbergHoffman.A2.PartB.Obligations.Count
public import AhlbergHoffman.A2.PartA.FiniteAncestryAux
public import AhlbergHoffman.A2.PartE.Core
public import AhlbergHoffman.A2.PartE.Core.CappedFusion
public import AhlbergHoffman.A2.PartE.Route.FusionCore

/-!
# The capped failure event is null

This is the first part of the fusion proposition, with caps.

The proof is the proof of `measure_fusionFailure_eq_zero` in `PartD` (`PartD/Route/FusionRoute/FailureNull.lean` with
`ResamplingData.lean`) for the capped class `PartE.cappedClass`: the data of the resampling count
(`PartB.measure_eq_zero_of_resampling_count`) are the failure event `A`, the input cutoffs and the eligibility events of
`PartB` (cap independent), and the output events of the finitely many output paths. The three inputs that depend on the
caps enter as explicit hypotheses:

* `h04`: `exists_borel_lexLeast_cappedClass_route` (the Borel lexicographically least member of the capped class);
* `h06`: `measurableSet_cappedFailure_route` (the capped failure event is Borel);
* `h11`: `exists_cappedOutput_paths_route` (the finite family of measurable output paths);

and the deterministic lowering core is `cappedFusion_lowering_core_route` (`Route/FusionCore.lean`).

* `capNull_resampling_data` (private): the measurable input and output events of the resampling count for the
  capped failure event, on a measurable set `G` of metric configurations;
* `measure_cappedFailure_eq_zero_route_of_paths`: the capped failure event is null.
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal NNReal

namespace AhlbergHoffman.A2.PartE

open PartB.CornerFlux PartB.CornerFlux.Contour PartD
open PartB.Transfer

/-- Measurable input and output events for the resampling count of the capped failure event at a fixed root, with the
Borel least member `h04`, the Borel failure event `h06` and the output paths `h11`. -/
private theorem capNull_resampling_data (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (v : Vertex) (Q : List Vertex) (caps : List (Vertex × ℚ)) (C : List Connector) (x : Vertex)
    (h04 : ∀ (v : Vertex) (Q : List Vertex) (caps : List (Vertex × ℚ)) (C : List Connector),
      ∃ sel : Config → Ray, (∀ k, Measurable fun ω => sel ω k) ∧
        ∀ ω, (cappedClass ω v Q caps C).Nonempty →
          sel ω ∈ cappedClass ω v Q caps C ∧ ∀ g ∈ cappedClass ω v Q caps C, LexLE (sel ω) g)
    (h06 : ∀ (v : Vertex) (Q : List Vertex) (caps : List (Vertex × ℚ)) (C : List Connector) (x : Vertex),
      MeasurableSet {ω : Config | CappedFailure ω v Q caps C x})
    (h11 : ∀ (v : Vertex) (Q : List Vertex) (caps : List (Vertex × ℚ)) (C : List Connector) (x : Vertex),
      ∃ out : Fin (C.length + 2) → Config → Ray, (∀ j k, Measurable fun ω => out j ω k) ∧
        ∀ ω, (∃ c : Connector, c.1 = x ∧ (cappedClass ω v Q caps (c :: C)).Nonempty) →
          (∀ j, ∃ u : Vertex, (u = v ∨ u = x ∨ ∃ c ∈ C, c.1 = u) ∧ out j ω ∈ rays ω u) ∧
          ∀ e : Edge, (∀ c : Connector, c.1 = x → ∀ h' ∈ cappedClass ω v Q caps (c :: C),
            RayUsesEdge h' e ∨ ∃ c' ∈ c :: C, RayUsesEdge (connectorRay c'.1 c'.2.1 h' c'.2.2) e) →
              ∃ j, RayUsesEdge (out j ω) e)
    {G : Set Config} (hG : MeasurableSet G) (hGm : ∀ ω ∈ G, IsMetricConfig ω)
    (hbad : P (G ∩ {ω | CappedFailure ω v Q caps C x}) ≠ 0) :
    ∃ (t δ a b : ℝ) (A : Set Config) (Cn : ℕ → Set Config) (elig R : ℕ → Edge → Set Config),
      0 < δ ∧ 0 < a ∧ 0 < b ∧
      (∀ e : Edge, ∀ᵐ ω ∂P, δ < condExp (otherEdges e) P
        ({ω' : Config | (ω' e : ℝ) < t - δ}.indicator fun _ => (1 : ℝ)) ω) ∧
      MeasurableSet A ∧ P A ≠ 0 ∧
      (∀ n, MeasurableSet (Cn n)) ∧ Tendsto (fun n => P (Cn n)) atTop (𝓝 1) ∧
      (∀ n e, MeasurableSet (elig n e)) ∧ (∀ n e, MeasurableSet (R n e)) ∧
      (∀ n e, R n e ⊆ Aᶜ) ∧
      (∀ n, ∀ ω ∈ A ∩ Cn n, ∃ F : Finset Edge,
        (∀ e ∈ F, ¬ PartB.IsBoxEdge n e ∧ ω ∈ elig n e) ∧ a * n ≤ F.card) ∧
      (∀ n ω, ∀ F : Finset Edge,
        (∀ e ∈ F, ¬ PartB.IsBoxEdge n e ∧ ω ∈ R n e) → (F.card : ℝ) ≤ b * n) ∧
      ∀ n e, ¬ PartB.IsBoxEdge n e → ∀ ω ∈ A ∩ Cn n ∩ elig n e,
        ∀ s : ℝ≥0, (s : ℝ) < t - δ → Function.update ω e s ∈ R n e ∪ Gᶜ := by
  classical
  obtain ⟨t, δ, γ, -, hδ, hγ, hlow, hheavy⟩ := hP.downwardFiniteEnergy
  obtain ⟨h, hhm, hhs⟩ := h04 v Q caps C
  have hh : Measurable h := Measurable.of_eval hhm
  let A : Set Config := G ∩ {ω | CappedFailure ω v Q caps C x}
  have hA : MeasurableSet A := hG.inter (h06 v Q caps C x)
  have hmetric (ω : Config) (hω : ω ∈ A) : IsMetricConfig ω := hGm ω hω.1
  have hclass (ω : Config) (hω : ω ∈ A) : h ω ∈ cappedClass ω v Q caps C := (hhs ω hω.2.1).1
  have hray (ω : Config) (hω : ω ∈ A) : h ω ∈ rays ω v := (hclass ω hω).1.1.1
  let m : ℕ := (C.map fun c => c.2.2).sum
  have hqm (c : Connector) (hc : c ∈ C) : c.2.2 ≤ m :=
    List.le_sum_of_mem (List.mem_map_of_mem hc)
  obtain ⟨out, houtm, houts⟩ := h11 v Q caps C x
  have hout (j : Fin (C.length + 2)) : Measurable (out j) := Measurable.of_eval (houtm j)
  obtain ⟨L₀, hlength⟩ := hP.linearGeodesicLength
  let L := max L₀ 0
  have hL : 0 ≤ L := le_max_right _ _
  let k : ℕ := ⌈4 * L + 1⌉₊
  let K : ℕ → ℕ := fun n => n * k
  let b : ℝ := (C.length + 2 : ℕ) * (k : ℝ) + 1
  have hb : 0 < b := add_pos_of_nonneg_of_pos (by positivity) zero_lt_one
  let roots : Finset Vertex := {v, x} ∪ C.toFinset.image Prod.fst
  let B : ℕ := roots.sup fun u => (max |u.1| |u.2|).toNat
  have hroot (u : Vertex) (hu : u = v ∨ u = x ∨ ∃ c ∈ C, c.1 = u)
      (n : ℕ) (hBn : B ≤ n) : max |u.1| |u.2| ≤ (2 * n : ℕ) := by
    have humem : u ∈ roots := by
      rcases hu with rfl | rfl | ⟨c, hc, rfl⟩
      · exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
      · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨c, List.mem_toFinset.2 hc, rfl⟩)
    have hsup : (max |u.1| |u.2|).toNat ≤ B :=
      Finset.le_sup (f := fun u => (max |u.1| |u.2|).toNat) humem
    have := Int.self_le_toNat (max |u.1| |u.2|)
    omega
  obtain ⟨Cut, hCut, hCutlim, hCutcount⟩ :=
    exists_inputCutoff_events P hh hA hmetric hray m hδ hγ.le
  let C₀ : ℕ → Set Config := fun n =>
    heavyEvent t γ n ∩ PartA.BoxLengthEvent L₀ (2 * n) ∩ Cut n
  let Cn : ℕ → Set Config := fun n => if 0 < n ∧ B ≤ n then C₀ n else ∅
  have hC₀ (n : ℕ) : MeasurableSet (C₀ n) :=
    ((measurableSet_heavyEvent t γ n).inter (PartA.measurableSet_boxLengthEvent L₀ (2 * n))).inter (hCut n)
  have hCn (n : ℕ) : MeasurableSet (Cn n) := by
    dsimp only [Cn]
    split_ifs
    · exact hC₀ n
    · exact MeasurableSet.empty
  have hCnmem (n : ℕ) (ω : Config) (hω : ω ∈ Cn n) : ω ∈ C₀ n ∧ 0 < n ∧ B ≤ n := by
    dsimp only [Cn] at hω
    split_ifs at hω with hn
    · exact ⟨hω, hn⟩
    · exact hω.elim
  have htwon : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
    tendsto_atTop_mono (fun n => (by omega : n ≤ 2 * n))
      (tendsto_id : Tendsto (fun n : ℕ => n) atTop atTop)
  have hC₀lim : Tendsto (fun n => P (C₀ n)) atTop (𝓝 1) :=
    tendsto_measure_inter_one P (fun n => (measurableSet_heavyEvent t γ n).inter
      (PartA.measurableSet_boxLengthEvent L₀ (2 * n))) hCut
      (tendsto_measure_inter_one P (measurableSet_heavyEvent t γ)
        (fun n => PartA.measurableSet_boxLengthEvent L₀ (2 * n)) hheavy (hlength.comp htwon)) hCutlim
  have hCnlim : Tendsto (fun n => P (Cn n)) atTop (𝓝 1) := by
    apply hC₀lim.congr'
    filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop B] with n hn hBn
    simp only [Cn, show 0 < n by omega, hBn, and_self, ite_true]
  let R : ℕ → Edge → Set Config := fun n e =>
    Aᶜ ∩ ⋃ j : Fin (C.length + 2), prefixEdgeEvent (out j) (K n) e
  refine ⟨t, δ, γ, b, A, Cn, eligibleEvent h v x m t δ, R, hδ, hγ, hb, hlow,
    hA, hbad, hCn, hCnlim, measurableSet_eligibleEvent hh v x m t δ,
    fun n e => hA.compl.inter (MeasurableSet.iUnion fun j => measurableSet_prefixEdgeEvent (hout j) (K n) e),
    fun _ _ _ hω => hω.1, ?_, ?_, ?_⟩
  · intro n ω hω
    have hc := (hCnmem n ω hω.2).1
    exact hCutcount n ω ⟨⟨hω.1, hc.2⟩, hc.1.1⟩
  · intro n ω F hF
    have hcard := card_le_of_mem_prefixEdgeEvents out (K n) ω F fun e he =>
      mem_iUnion.1 (hF e he).2.2
    have hcard' : (F.card : ℝ) ≤ (C.length + 2 : ℕ) * (K n : ℝ) := by exact_mod_cast hcard
    dsimp only [K, b] at hcard' ⊢
    push_cast at hcard' ⊢
    nlinarith only [hcard', (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  · intro n e _ ω hω s hs
    by_cases hω'G : Function.update ω e s ∈ G
    · left
      have hωA : ω ∈ A := hω.1.1
      have hω' := hGm _ hω'G
      obtain ⟨hin, hweight, N, i, hmi, hNi, he, hcut, hex⟩ := hω.2
      have hsle : s ≤ ω e := by
        exact_mod_cast (hs.trans ((sub_lt_self t hδ).trans hweight)).le
      obtain ⟨hnot, hne, hforce⟩ := cappedFusion_lowering_core_route (hmetric ω hωA) hωA.2
        (hclass ω hωA) hδ hweight hs hω' hNi (fun c hc => (hqm c hc).trans hmi) he
        (fun z hz => hcut z (Or.inr hz)) hex
      have hext : ∃ c : Connector, c.1 = x ∧
          (cappedClass (Function.update ω e s) v Q caps (c :: C)).Nonempty := by
        by_contra hno
        apply hnot
        apply cappedFailure_iff_route.2
        refine ⟨hne, fun c hcx => Set.eq_empty_iff_forall_notMem.2 fun g hg => ?_⟩
        exact hno ⟨c, hcx, g, hg⟩
      obtain ⟨hrays, hcharge⟩ := houts _ hext
      obtain ⟨j, l, hl⟩ := hcharge e hforce
      obtain ⟨u, hu, hjray⟩ := hrays j
      have hc := hCnmem n ω hω.1.2
      have hbound : ∀ u z : Vertex, max |u.1| |u.2| ≤ (2 * n : ℕ) →
          max |z.1| |z.2| ≤ (2 * n : ℕ) → ∀ p : grid.Walk u z,
            p.IsPath → IsGeodesic ω p → (p.length : ℝ) ≤ L * ((2 * n : ℕ) : ℝ) := by
        intro u z hu hz p hp hgeo
        exact (hc.1.1.2 u z hu hz p hp hgeo).trans
          (mul_le_mul_of_nonneg_right (le_max_left L₀ 0) (Nat.cast_nonneg (2 * n)))
      have hlen := edge_index_le_of_update hsle hω' hbound hin (hroot u hu n hc.2.2) hjray hl hL
      push_cast at hlen
      have hceil : 4 * L + 1 ≤ (k : ℝ) := Nat.le_ceil _
      have hln : l < K n := by
        have hn : (1 : ℝ) ≤ n := by exact_mod_cast hc.2.1
        have hlK : (l + 1 : ℕ) ≤ (K n : ℝ) := by
          dsimp only [K]
          push_cast
          nlinarith only [hlen, mul_le_mul_of_nonneg_right hceil (Nat.cast_nonneg n), hn]
        have : l + 1 ≤ K n := by exact_mod_cast hlK
        omega
      exact ⟨fun ha => hnot ha.2, mem_iUnion.2 ⟨j, l, hln, hl⟩⟩
    · exact Or.inr hω'G

/-- **The capped failure event is null**, from the paths. Assume A2; for
every root `v`, prefix path `Q`, finite list `caps` of rational caps, finite list `C` of connector conditions and
source `x`, the event where `S_{v,Q,caps,C}(ω)` is nonempty but no member has a coalescing geodesic ray from `x` has
`P`-measure `0`. The hypotheses `h04`, `h06`, `h11` are the three inputs listed above. -/
theorem measure_cappedFailure_eq_zero_route_of_paths (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (v : Vertex) (Q : List Vertex) (caps : List (Vertex × ℚ)) (C : List Connector)
    (x : Vertex)
    (h04 : ∀ (v : Vertex) (Q : List Vertex) (caps : List (Vertex × ℚ)) (C : List Connector),
      ∃ sel : Config → Ray, (∀ k, Measurable fun ω => sel ω k) ∧
        ∀ ω, (cappedClass ω v Q caps C).Nonempty →
          sel ω ∈ cappedClass ω v Q caps C ∧ ∀ g ∈ cappedClass ω v Q caps C, LexLE (sel ω) g)
    (h06 : ∀ (v : Vertex) (Q : List Vertex) (caps : List (Vertex × ℚ)) (C : List Connector) (x : Vertex),
      MeasurableSet {ω : Config | CappedFailure ω v Q caps C x})
    (h11 : ∀ (v : Vertex) (Q : List Vertex) (caps : List (Vertex × ℚ)) (C : List Connector) (x : Vertex),
      ∃ out : Fin (C.length + 2) → Config → Ray, (∀ j k, Measurable fun ω => out j ω k) ∧
        ∀ ω, (∃ c : Connector, c.1 = x ∧ (cappedClass ω v Q caps (c :: C)).Nonempty) →
          (∀ j, ∃ u : Vertex, (u = v ∨ u = x ∨ ∃ c ∈ C, c.1 = u) ∧ out j ω ∈ rays ω u) ∧
          ∀ e : Edge, (∀ c : Connector, c.1 = x → ∀ h' ∈ cappedClass ω v Q caps (c :: C),
            RayUsesEdge h' e ∨ ∃ c' ∈ c :: C, RayUsesEdge (connectorRay c'.1 c'.2.1 h' c'.2.2) e) →
              ∃ j, RayUsesEdge (out j ω) e) :
    P {ω : Config | CappedFailure ω v Q caps C x} = 0 := by
  let G : Set Config := {ω | IsMetricConfig ω}
  have hG : MeasurableSet G := measurableSet_isMetricConfig_proof
  have hGae : ∀ᵐ ω ∂P, ω ∈ G := ae_isMetricConfig P hP
  have hnull : P (G ∩ {ω | CappedFailure ω v Q caps C x}) = 0 := by
    by_contra hbad
    obtain ⟨t, δ, a, b, A, Cn, elig, R, hδ, ha, hb, hlow, hA, hApos,
      hCn, hCnlim, helig, hR, hRA, hcount, hsum, hmap⟩ :=
      capNull_resampling_data P hP v Q caps C x h04 h06 h11 hG (fun _ hω => hω) hbad
    have hcond (n : ℕ) (e : Edge) (he : ¬ PartB.IsBoxEdge n e) :
        (fun ω => δ * P[(A ∩ Cn n ∩ elig n e).indicator (fun _ => (1 : ℝ)) | otherEdges e] ω) ≤ᵐ[P]
          P[(R n e).indicator (fun _ => (1 : ℝ)) | otherEdges e] := by
      have h := PartB.condExp_indicator_le_of_lower P e (hlow e)
        ((hA.inter (hCn n)).inter (helig n e)) ((hR n e).union hG.compl) (hmap n e he)
      filter_upwards [h, condExp_indicator_union_compl_ae_eq P e (R := R n e) hGae] with ω hω heq
      simpa only [heq] using hω
    exact hApos (PartB.measure_eq_zero_of_resampling_count P hA hCn hCnlim ha hb hδ
      elig helig R hR hRA hcount hsum hcond)
  calc
    P {ω | CappedFailure ω v Q caps C x} = P (G ∩ {ω | CappedFailure ω v Q caps C x}) := by
      apply measure_congr
      filter_upwards [hGae] with ω hω
      simp only [mem_inter_iff, mem_ofPred_eq, hω, true_and]
    _ = 0 := hnull

end AhlbergHoffman.A2.PartE
