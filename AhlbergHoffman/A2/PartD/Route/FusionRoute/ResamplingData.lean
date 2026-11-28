/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartD.Route.FusionRoute.LoweringCore
public import AhlbergHoffman.A2.PartD.Route.FusionRoute.EdgeCount
public import AhlbergHoffman.A2.PartD.Route.FusionRoute.Outputs
public import AhlbergHoffman.A2.PartD.Route.FusionClassSelect
public import AhlbergHoffman.A2.PartB.TransferAux.Resample.Probability
public import AhlbergHoffman.A2.PartA.FiniteAncestryAux

/-!
# Resampling data for the fusion failure event

The input is a measurable member of the nonempty connector class. Outputs comprise the selected
extension and its finitely many connector rays. Eligibility and input cutoffs are those of the resampling
count lemma in `PartB`; the original box length bound controls the prefix index after lowering.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped NNReal Topology

namespace AhlbergHoffman.A2.PartD

open PartB.Transfer

/-- Measurable input and output events for the resampling count at any fixed root. -/
theorem exists_fusion_resampling_data (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (v : ℤ × ℤ) (Q : List (ℤ × ℤ)) (C : List Connector) (x : ℤ × ℤ)
    {G : Set Config} (hG : MeasurableSet G) (hGm : ∀ ω ∈ G, IsMetricConfig ω)
    (hbad : P (G ∩ {ω | FusionFailure ω v Q C x}) ≠ 0) :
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
  obtain ⟨h, hhm, hhs⟩ := exists_borel_lexLeast_fusionClass_proof v Q C
  have hh : Measurable h := Measurable.of_eval hhm
  let A : Set Config := G ∩ {ω | FusionFailure ω v Q C x}
  have hA : MeasurableSet A := hG.inter (measurableSet_fusionFailure_proof v Q C x)
  have hmetric (ω : Config) (hω : ω ∈ A) : IsMetricConfig ω := hGm ω hω.1
  have hclass (ω : Config) (hω : ω ∈ A) : h ω ∈ fusionClass ω v Q C := (hhs ω hω.2.1).1
  have hray (ω : Config) (hω : ω ∈ A) : h ω ∈ rays ω v := (hclass ω hω).1.1
  let m : ℕ := (C.map fun c => c.2.2).sum
  have hqm (c : Connector) (hc : c ∈ C) : c.2.2 ≤ m :=
    List.le_sum_of_mem (List.mem_map_of_mem hc)
  obtain ⟨out, houtm, houts⟩ := exists_fusion_output_paths v Q C x
  have hout (j : Fin (C.length + 2)) : Measurable (out j) := Measurable.of_eval (houtm j)
  obtain ⟨L₀, hlength⟩ := hP.linearGeodesicLength
  let L := max L₀ 0
  have hL : 0 ≤ L := le_max_right _ _
  let k : ℕ := ⌈4 * L + 1⌉₊
  let K : ℕ → ℕ := fun n => n * k
  let b : ℝ := (C.length + 2 : ℕ) * (k : ℝ) + 1
  have hb : 0 < b := add_pos_of_nonneg_of_pos (by positivity) zero_lt_one
  let roots : Finset (ℤ × ℤ) := {v, x} ∪ C.toFinset.image Prod.fst
  let B : ℕ := roots.sup fun u => (max |u.1| |u.2|).toNat
  have hroot (u : ℤ × ℤ) (hu : u = v ∨ u = x ∨ ∃ c ∈ C, c.1 = u)
      (n : ℕ) (hBn : B ≤ n) : max |u.1| |u.2| ≤ (2 * n : ℕ) := by
    have humem : u ∈ roots := by
      rcases hu with rfl | rfl | ⟨c, hc, rfl⟩
      · exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
      · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨c, List.mem_toFinset.2 hc, rfl⟩)
    have hsup : (max |u.1| |u.2|).toNat ≤ B := Finset.le_sup (f := fun u => (max |u.1| |u.2|).toNat) humem
    have := Int.self_le_toNat (max |u.1| |u.2|)
    omega
  obtain ⟨Cut, hCut, hCutlim, hCutcount⟩ := exists_inputCutoff_events P hh hA hmetric hray m hδ hγ.le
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
      obtain ⟨hnot, hne, hforce⟩ := fusion_lowering_core (hmetric ω hωA) hωA.2 (hclass ω hωA)
        hδ hweight hs hω' hNi (fun c hc => (hqm c hc).trans hmi) he
        (fun z hz => hcut z (Or.inr hz)) hex
      have hext : ∃ c : Connector, c.1 = x ∧
          (fusionClass (Function.update ω e s) v Q (c :: C)).Nonempty := by
        by_contra hno
        apply hnot
        apply fusionFailure_iff.2
        refine ⟨hne, fun c hcx => Set.eq_empty_iff_forall_notMem.2 fun g hg => ?_⟩
        exact hno ⟨c, hcx, g, hg⟩
      obtain ⟨hrays, hcharge⟩ := houts _ hext
      obtain ⟨j, l, hl⟩ := hcharge e hforce
      obtain ⟨u, hu, hjray⟩ := hrays j
      have hc := hCnmem n ω hω.1.2
      have hbound : ∀ u z : ℤ × ℤ, max |u.1| |u.2| ≤ (2 * n : ℕ) →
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

end AhlbergHoffman.A2.PartD
