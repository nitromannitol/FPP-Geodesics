/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.TransferAux.Resample.Probability
public import AhlbergHoffman.A2.PartB.TransferAux.Resample.LoweringMax
public import AhlbergHoffman.A2.PartB.TransferAux.Resample.Count
public import AhlbergHoffman.A2.PartA.FiniteAncestryAux

/-!
# Measurable resampling data for one fixed cylinder maximum

Borel separation replaces a bad-prefix code: the analytic bad-limit set is
disjoint from the analytic set of successful lowering images. A Borel event
between them supplies the failure event in the counting argument.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped NNReal Topology

namespace AhlbergHoffman.A2.PartB.Transfer

open AhlbergHoffman.Planar

def maximumDomain (h E : Config → ℕ → ℤ × ℤ) (G : Set Config)
    (v : ℤ × ℤ) (p : ℕ → ℤ × ℤ) (m : ℕ) : Set Config :=
  {ω | ω ∈ G ∧ h ω ∈ rays ω v ∧ AgreeUpTo (h ω) p m ∧ ¬ AgreeUpTo (h ω) (E ω) m}

def badMaximumLimits (h E : Config → ℕ → ℤ × ℤ) (x : ℤ × ℤ) : Set Config :=
  {ω | ∃ k, IsGeodesicPrefixLimit ω x (h ω) k ∧
    ¬ (Coalesce k (h ω) ∨ Coalesce k (E ω) ∨ EndsCCW (E ω) (h ω) k)}

theorem measurableSet_maximumDomain {h E : Config → ℕ → ℤ × ℤ}
    (hh : Measurable h) (hE : Measurable E) {G : Set Config} (hG : MeasurableSet G)
    (v : ℤ × ℤ) (p : ℕ → ℤ × ℤ) (m : ℕ) :
    MeasurableSet (maximumDomain h E G v p m) :=
  hG.inter ((measurableSet_mem_rays measurable_id hh v).inter
    ((measurableSet_agreeUpTo hh measurable_const m).inter (measurableSet_agreeUpTo hh hE m).compl))

/-- All the sets supplied to the resampling count are measurable; the output is charged to
one fixed selected prefix, independently of the changed edge. -/
theorem exists_resampling_data_of_selected_maximum_failure
    (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {h E Ex : Config → ℕ → ℤ × ℤ} (hh : Measurable h) (hE : Measurable E)
    {G : Set Config} (hG : MeasurableSet G)
    {v x : ℤ × ℤ} {p : ℕ → ℤ × ℤ} {m : ℕ}
    (hgood : ∀ ω ∈ G, IsMetricConfig ω ∧ E ω ∈ rays ω v ∧ Ex ω ∈ rays ω x ∧
      Coalesce (Ex ω) (E ω))
    (hsel : ∀ ω, IsMetricConfig ω → (∃ b ∈ rays ω v, AgreeUpTo b p m) →
      h ω ∈ rays ω v ∧ AgreeUpTo (h ω) p m ∧
      ∀ b ∈ rays ω v, AgreeUpTo b p m → rayCode b ≤ rayCode (h ω))
    (hbad : P (maximumDomain h E G v p m ∩ badMaximumLimits h E x) ≠ 0) :
    ∃ (t δ a b : ℝ) (A : Set Config) (C : ℕ → Set Config)
      (elig R : ℕ → Edge → Set Config),
      0 < δ ∧ 0 < a ∧ 0 < b ∧
      (∀ e : Edge, ∀ᵐ ω ∂P, δ < condExp (otherEdges e) P
        ({ω' : Config | (ω' e : ℝ) < t - δ}.indicator fun _ => (1 : ℝ)) ω) ∧
      MeasurableSet A ∧ P A ≠ 0 ∧
      (∀ n, MeasurableSet (C n)) ∧ Tendsto (fun n => P (C n)) atTop (𝓝 1) ∧
      (∀ n e, MeasurableSet (elig n e)) ∧ (∀ n e, MeasurableSet (R n e)) ∧
      (∀ n e, R n e ⊆ Aᶜ) ∧
      (∀ n, ∀ ω ∈ A ∩ C n, ∃ F : Finset Edge,
        (∀ e ∈ F, ¬ IsBoxEdge n e ∧ ω ∈ elig n e) ∧ a * n ≤ F.card) ∧
      (∀ n ω, ∀ F : Finset Edge,
        (∀ e ∈ F, ¬ IsBoxEdge n e ∧ ω ∈ R n e) → (F.card : ℝ) ≤ b * n) ∧
      ∀ n e, ¬ IsBoxEdge n e → ∀ ω ∈ A ∩ C n ∩ elig n e,
        ∀ s : NNReal, (s : ℝ) < t - δ → Function.update ω e s ∈ R n e ∪ Gᶜ := by
  classical
  obtain ⟨t, δ, γ, -, hδ, hγ, hlow, hheavy⟩ := hP.downwardFiniteEnergy
  let D := maximumDomain h E G v p m
  have hD : MeasurableSet D := measurableSet_maximumDomain hh hE hG v p m
  have hmetric (ω : Config) (hω : ω ∈ D) : IsMetricConfig ω := (hgood ω hω.1).1
  have hray (ω : Config) (hω : ω ∈ D) : h ω ∈ rays ω v := hω.2.1
  have hmin (ω : Config) (hω : ω ∈ D) :
      ∀ b ∈ rays ω v, AgreeUpTo b (h ω) m → rayCode b ≤ rayCode (h ω) := by
    intro b hb hbh
    exact (hsel ω (hmetric ω hω) ⟨h ω, hω.2.1, hω.2.2.1⟩).2.2 b hb
      (fun j hj => (hbh j hj).trans (hω.2.2.1 j hj))
  let U (n : ℕ) (e : Edge) := {z : Config × NNReal |
    z.1 ∈ D ∧ z.1 ∈ eligibleEvent h v x m t δ n e ∧
      (z.2 : ℝ) < t - δ ∧ Function.update z.1 e z.2 ∈ G}
  let S : Set Config := ⋃ n : ℕ, ⋃ e : Edge,
    (fun z : Config × NNReal => Function.update z.1 e z.2) '' U n e
  have hU (n : ℕ) (e : Edge) : MeasurableSet (U n e) :=
    (hD.preimage measurable_fst).inter
      (((measurableSet_eligibleEvent hh v x m t δ n e).preimage measurable_fst).inter
        ((measurableSet_lt measurable_snd.coe_nnreal_real measurable_const).inter
          (hG.preimage measurable_update')))
  have hS : AnalyticSet S := AnalyticSet.iUnion fun n => AnalyticSet.iUnion fun e =>
    (hU n e).analyticSet_image measurable_update'
  let F := D ∩ badMaximumLimits h E x
  have hF : AnalyticSet F := by
    rw [show F = D ∩ badMaximumLimits h E x from rfl, Set.inter_eq_iInter]
    apply AnalyticSet.iInter
    intro b
    cases b
    · exact analyticSet_badMaximumPrefixLimit hh hE x
    · exact hD.analyticSet
  have hdisj : Disjoint F S := by
    apply Set.disjoint_left.2
    intro ω hωF hωS
    obtain ⟨n, e, z, hz, rfl⟩ : ∃ n e, ∃ z ∈ U n e,
        Function.update z.1 e z.2 = ω := by
      simpa only [S, mem_iUnion, mem_image] using hωS
    have hω := hz.1
    obtain ⟨_, hweight, N, i, hmi, hNi, he, hcut, hex⟩ := hz.2.1
    have hω' := hωF.1
    have hg := hgood _ hω'.1
    obtain ⟨k, hk, hkbad⟩ := hωF.2
    exact hkbad (lowering_maximum_transfer (hmetric _ hω) hδ hweight hz.2.2.1 hg.1
      (hray _ hω) hω'.2.1
      (fun j hj => (hω'.2.2.1 j hj).trans (hω.2.2.1 j hj).symm)
      (hmin _ hω) (hmin _ hω') hg.2.1 hg.2.2.1 hg.2.2.2 hω'.2.2.2
      hmi hNi he hcut hex k hk)
  obtain ⟨A₀, hFA, hSA, hA₀⟩ := hF.measurablySeparable hS hdisj
  let A := A₀ ∩ D
  have hA : MeasurableSet A := hA₀.inter hD
  have hFA' : F ⊆ A := fun ω hω => ⟨hFA hω, hω.1⟩
  have hApos : P A ≠ 0 := fun hz => hbad (measure_mono_null hFA' hz)
  have hAS (ω : Config) (hω : ω ∈ S) : ω ∉ A := fun hωA =>
    Set.disjoint_left.1 hSA hω hωA.1
  obtain ⟨L₀, hlength⟩ := hP.linearGeodesicLength
  let L := max L₀ 0
  have hL : 0 ≤ L := le_max_right _ _
  let k : ℕ := ⌈4 * L + 1⌉₊
  let K : ℕ → ℕ := fun n => n * k
  let b : ℝ := (k : ℝ) + 1
  have hb : 0 < b := add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) zero_lt_one
  obtain ⟨Q, hQ, hQlim, hQcount⟩ := exists_inputCutoff_events P hh hD hmetric hray m hδ hγ.le
  let C₀ : ℕ → Set Config := fun n =>
    heavyEvent t γ n ∩ PartA.BoxLengthEvent L₀ (2 * n) ∩ Q n
  let C : ℕ → Set Config := fun n => if 0 < n ∧ max |v.1| |v.2| ≤ (2 * n : ℕ) then C₀ n else ∅
  have hC₀ (n : ℕ) : MeasurableSet (C₀ n) :=
    ((measurableSet_heavyEvent t γ n).inter (PartA.measurableSet_boxLengthEvent L₀ (2 * n))).inter (hQ n)
  have hC (n : ℕ) : MeasurableSet (C n) := by
    dsimp only [C]
    split_ifs
    · exact hC₀ n
    · exact MeasurableSet.empty
  have hCmem (n : ℕ) (ω : Config) (hω : ω ∈ C n) :
      ω ∈ C₀ n ∧ 0 < n ∧ max |v.1| |v.2| ≤ (2 * n : ℕ) := by
    dsimp only [C] at hω
    split_ifs at hω with hn
    · exact ⟨hω, hn⟩
    · exact hω.elim
  have htwon : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
    tendsto_atTop_mono (fun n => (by omega : n ≤ 2 * n))
      (tendsto_id : Tendsto (fun n : ℕ => n) atTop atTop)
  have hC₀lim : Tendsto (fun n => P (C₀ n)) atTop (𝓝 1) :=
    tendsto_measure_inter_one P (fun n => (measurableSet_heavyEvent t γ n).inter
      (PartA.measurableSet_boxLengthEvent L₀ (2 * n))) hQ
      (tendsto_measure_inter_one P (measurableSet_heavyEvent t γ)
        (fun n => PartA.measurableSet_boxLengthEvent L₀ (2 * n)) hheavy (hlength.comp htwon)) hQlim
  have hClim : Tendsto (fun n => P (C n)) atTop (𝓝 1) := by
    apply hC₀lim.congr'
    filter_upwards [eventually_ge_atTop 1,
      eventually_ge_atTop (max |v.1| |v.2|).toNat] with n hn hvn
    have hvn' : max |v.1| |v.2| ≤ (2 * n : ℕ) := by
      have := Int.self_le_toNat (max |v.1| |v.2|)
      omega
    simp only [C, show 0 < n by omega, hvn', and_self, ite_true]
  let R : ℕ → Edge → Set Config := fun n e => Aᶜ ∩ prefixEdgeEvent h (K n) e
  refine ⟨t, δ, γ, b, A, C, eligibleEvent h v x m t δ, R, hδ, hγ, hb, hlow,
    hA, hApos, hC, hClim, measurableSet_eligibleEvent hh v x m t δ,
    fun n e => hA.compl.inter (measurableSet_prefixEdgeEvent hh (K n) e),
    fun _ _ _ hω => hω.1, ?_, ?_, ?_⟩
  · intro n ω hω
    have hc : ω ∈ C₀ n := (hCmem n ω hω.2).1
    exact hQcount n ω ⟨⟨hω.1.2, hc.2⟩, hc.1.1⟩
  · intro n ω H hH
    have hcard := card_le_of_prefixEdgeEvent h (K n) ω H (fun e he => (hH e he).2.2)
    have hcard' : (H.card : ℝ) ≤ K n := by exact_mod_cast hcard
    dsimp only [K, b] at hcard' ⊢
    push_cast at hcard' ⊢
    nlinarith only [hcard', (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  · intro n e _ ω hω s hs
    by_cases hω'G : Function.update ω e s ∈ G
    · left
      have hωD : ω ∈ D := hω.1.1.2
      obtain ⟨hin, hweight, N, i, hmi, hNi, he, hcut, hex⟩ := hω.2
      have hsle : s ≤ ω e := by
        exact_mod_cast (hs.trans ((sub_lt_self t hδ).trans hweight)).le
      have hω' := (hgood _ hω'G).1
      have hh' := mem_rays_update_of_edge (hmetric _ hωD) hsle (hray _ hωD) he
      obtain ⟨ha, hap, haminp⟩ := hsel _ hω' ⟨h ω, hh', hωD.2.2.1⟩
      have hah : AgreeUpTo (h (Function.update ω e s)) (h ω) m :=
        fun j hj => (hap j hj).trans (hωD.2.2.1 j hj).symm
      have hamin : ∀ c ∈ rays (Function.update ω e s) v,
          AgreeUpTo c (h (Function.update ω e s)) m →
            rayCode c ≤ rayCode (h (Function.update ω e s)) := by
        intro c hc hca
        exact haminp c hc (fun j hj => (hca j hj).trans (hap j hj))
      obtain ⟨_, l, hl⟩ := maximum_update_uses_edge_of_code (hmetric _ hωD) hsle hω'
        (hray _ hωD) he ha hah (hmin _ hωD) hamin
      have hc := hCmem n ω hω.1.2
      have hbound : ∀ u z : ℤ × ℤ, max |u.1| |u.2| ≤ (2 * n : ℕ) →
          max |z.1| |z.2| ≤ (2 * n : ℕ) → ∀ r : grid.Walk u z,
            r.IsPath → IsGeodesic ω r → (r.length : ℝ) ≤ L * ((2 * n : ℕ) : ℝ) := by
        intro u z hu hz r hr hgeo
        exact (hc.1.1.2 u z hu hz r hr hgeo).trans
          (mul_le_mul_of_nonneg_right (le_max_left L₀ 0) (Nat.cast_nonneg (2 * n)))
      have hlen := edge_index_le_of_update hsle hω' hbound hin hc.2.2 ha hl hL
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
      refine ⟨hAS _ ?_, l, hln, hl⟩
      exact mem_iUnion.2 ⟨n, mem_iUnion.2 ⟨e, ⟨(ω, s), ⟨hωD, hω.2, hs, hω'G⟩, rfl⟩⟩⟩
    · exact Or.inr hω'G

end AhlbergHoffman.A2.PartB.Transfer
