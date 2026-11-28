/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.PalmSystem.Q0MeasurePrefixes

/-!
# Borel internal Palm sets

Extend the jointly Borel one-sided rays from their
Borel product domain, and use the countable prefix characterization.
-/

@[expose] public section
open MeasureTheory Set
open scoped Topology
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux

theorem Route.F515 (hF503 : Stmt.F503) (hF514 : Stmt.F514)
    (hF303 : Stmt.F303) (hF222 : Stmt.F222) : Stmt.F515 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc H₀ hH₀
  classical
  obtain ⟨S, hSm, hSae, hspace⟩ := hF503 P hP hμ hQ hC hJ hc H₀ hH₀
  obtain ⟨B, hBm, hBae, hbin⟩ := hF303 P hP hμ hQ hC hJ.isChartArc
  obtain ⟨E, hEm, hEnull, hOmeas⟩ := hF222 P hP hμ hQ hC hJ hO
  obtain ⟨K, hKae, hKm, hK⟩ := (hF514 P hP hμ hQ hC hJ hO hc H₀ hH₀).exists_measurable_mem
  obtain ⟨L, hLae, hLm, hL⟩ := (realized_slopes_eq_slopeSet P hP).1.exists_measurable_mem
  let D := slopeSet P ∩ J.int μ
  have hDm : MeasurableSet D :=
    (PartA.isCompact_slopeSet P hP).isClosed.measurableSet.inter
      (OneSidedLimitsAux.measurableSet_chart_int μ J)
  let inc : E × D → Config × Slope := fun z => (z.1.1, z.2.1)
  have hi : MeasurableEmbedding inc :=
    (MeasurableEmbedding.subtype_coe hEm).prodMap (MeasurableEmbedding.subtype_coe hDm)
  obtain ⟨Gp, hGpm, hGp⟩ := hi.exists_measurable_extend (hOmeas 0 0).1 (fun _ => inferInstance)
  obtain ⟨Gm, hGmm, hGm⟩ := hi.exists_measurable_extend (hOmeas 0 0).2.1 (fun _ => inferInstance)
  obtain ⟨Gnp, hGnpm, hGnp⟩ := hi.exists_measurable_extend (hOmeas 0 0).2.2.2.2.1 (fun _ => inferInstance)
  obtain ⟨Gnm, hGnmm, hGnm⟩ := hi.exists_measurable_extend (hOmeas 0 0).2.2.2.2.2.1 (fun _ => inferInstance)
  let Ω := S ∩ (B ∩ (E ∩ (K ∩ L)))
  have hΩm : MeasurableSet Ω := hSm.inter (hBm.inter (hEm.inter (hKm.inter hLm)))
  have hEfull : ∀ᵐ ω ∂P, ω ∈ E := hEnull
  have hKfull : ∀ᵐ ω ∂P, ω ∈ K := hKae
  have hLfull : ∀ᵐ ω ∂P, ω ∈ L := hLae
  have hΩae : ∀ᵐ ω ∂P, ω ∈ Ω :=
    hSae.and (hBae.and (hEfull.and (hKfull.and hLfull)))
  have hspm : MeasurableSet {z : Config × Slope | z.1 ∈ Ω ∧ z ∈ palmSpace μ C J t₀ (H₀ : ℝ)} := by
    convert (hΩm.preimage measurable_fst).inter hspace using 1
    ext z
    simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage]
    exact ⟨fun h => ⟨h.1, h.1.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
  let A (s : Bool) (a b : Slope) (p : List Vertex) : Set Config :=
    if s then {ω | ω ∈ B ∧ (Qbi ω 0 (J.openBin μ a b) p).Nonempty}
    else {ω | ω ∈ B ∧ ∃ q ∈ Qbi₀ ω 0 (J.openBin μ a b),
      PartD.pathPrefix (fun n : ℕ => q (-(n : ℤ))) p.length = p}
  have hA (s : Bool) (a b : Slope) (hab : IsRationalBin μ Q J a b)
      (p : List Vertex) (hp : IsSimplePathFrom 0 p) : MeasurableSet (A s a b p) := by
    cases s
    · exact PalmSystemAux.measurableSet_backward_prefix_nonempty
        ((hbin 0 a b hab [] ⟨by simp, by simp⟩).2.2) p
    · exact (hbin 0 a b hab p hp).1
  let G : Bool → Config × Slope → Ray := fun s => if s then Gp else Gnp
  let H : Bool → Config × Slope → Ray := fun s => if s then Gm else Gnm
  let T (s : Bool) : Set (Config × Slope) := {z | ∃ (m : ℕ) (p : List Vertex),
    1 ≤ m ∧ p.length = m ∧ IsSimplePathFrom 0 p ∧
    p ≠ PartD.pathPrefix (G s z) m ∧ p ≠ PartD.pathPrefix (H s z) m ∧
    ∀ a ∈ Q ∩ J.arc μ, ∀ b ∈ Q ∩ J.arc μ,
      Chart.r a < Chart.r z.2 → Chart.r z.2 < Chart.r b → z.1 ∈ A s a b p}
  have hTm (s : Bool) : MeasurableSet (T s) := by
    apply PalmSystemAux.measurableSet_prefix_tests hQ.2.1 (A s) (hA s)
    · cases s
      · exact hGnpm
      · exact hGpm
    · cases s
      · exact hGnmm
      · exact hGmm
  let I (s : Bool) := if s then palmIntPlus μ C J t₀ (H₀ : ℝ) O
    else palmIntMinus μ C J t₀ (H₀ : ℝ) O
  have heq (s : Bool) : {z : Config × Slope | z.1 ∈ Ω ∧ z ∈ I s} =
      {z : Config × Slope | z.1 ∈ Ω ∧ z ∈ palmSpace μ C J t₀ (H₀ : ℝ)} ∩ T s := by
    ext z
    by_cases hω : z.1 ∈ Ω
    · have hs : z ∈ I s → z ∈ palmSpace μ C J t₀ (H₀ : ℝ) := by
        cases s <;> exact fun h => h.1
      by_cases hsp : z ∈ palmSpace μ C J t₀ (H₀ : ℝ)
      · have hωcopy := hω
        obtain ⟨_, hbase, he, hk, hl⟩ := hωcopy
        obtain ⟨_, _, _, _, q, hq, hlin, _⟩ := hsp.2.2
        have hρD : z.2 ∈ D := by
          refine ⟨?_, hsp.1⟩
          rw [← hL z.1 hl 0]
          exact ⟨fun n : ℕ => q n, ⟨hq.1, Bigeo.isRay_upperArm hq.2.2.1⟩, hlin⟩
        have hp : Gp z = O.Gp z.2 z.1 0 := congrFun hGp (⟨z.1, he⟩, ⟨z.2, hρD⟩)
        have hm : Gm z = O.Gm z.2 z.1 0 := congrFun hGm (⟨z.1, he⟩, ⟨z.2, hρD⟩)
        have hnp : Gnp z = O.Gnp z.2 z.1 0 := congrFun hGnp (⟨z.1, he⟩, ⟨z.2, hρD⟩)
        have hnm : Gnm z = O.Gnm z.2 z.1 0 := congrFun hGnm (⟨z.1, he⟩, ⟨z.2, hρD⟩)
        simp only [mem_ofPred_eq, mem_inter_iff, hω, hsp, true_and]
        have hiff := hK z.1 hk z.2 hsp
        cases s
        · rw [show z ∈ I false ↔ _ from hiff.2]
          constructor
          · rintro ⟨m, p, hm0, hlen, hsimple, hp0, hm0', ht⟩
            refine ⟨m, p, hm0, hlen, hsimple, ?_, ?_, ?_⟩
            · simpa only [G, Bool.false_eq_true, ite_false, hnp] using hp0
            · simpa only [H, Bool.false_eq_true, ite_false, hnm] using hm0'
            · intro a ha b hb h₁ h₂
              simpa only [A, Bool.false_eq_true, ite_false, mem_ofPred_eq, hbase, true_and, hlen] using ht a b ha hb h₁ h₂
          · rintro ⟨m, p, hm0, hlen, hsimple, hp0, hm0', ht⟩
            refine ⟨m, p, hm0, hlen, hsimple, ?_, ?_, ?_⟩
            · simpa only [G, Bool.false_eq_true, ite_false, hnp] using hp0
            · simpa only [H, Bool.false_eq_true, ite_false, hnm] using hm0'
            · intro a b ha hb h₁ h₂
              simpa only [A, Bool.false_eq_true, ite_false, mem_ofPred_eq, hbase, true_and, hlen] using ht a ha b hb h₁ h₂
        · rw [show z ∈ I true ↔ _ from hiff.1]
          constructor
          · rintro ⟨m, p, hm0, hlen, hsimple, hp0, hm0', ht⟩
            refine ⟨m, p, hm0, hlen, hsimple, ?_, ?_, ?_⟩
            · simpa only [G, Bool.true_eq, ite_true, hp] using hp0
            · simpa only [H, Bool.true_eq, ite_true, hm] using hm0'
            · intro a ha b hb h₁ h₂
              simpa only [A, Bool.true_eq, ite_true, mem_ofPred_eq, hbase, true_and] using ht a b ha hb h₁ h₂
          · rintro ⟨m, p, hm0, hlen, hsimple, hp0, hm0', ht⟩
            refine ⟨m, p, hm0, hlen, hsimple, ?_, ?_, ?_⟩
            · simpa only [G, Bool.true_eq, ite_true, hp] using hp0
            · simpa only [H, Bool.true_eq, ite_true, hm] using hm0'
            · intro a b ha hb h₁ h₂
              simpa only [A, Bool.true_eq, ite_true, mem_ofPred_eq, hbase, true_and] using ht a ha b hb h₁ h₂
      · simp only [mem_ofPred_eq, mem_inter_iff, hω, hsp, true_and, false_and]
        exact iff_false_intro (fun h => hsp (hs h))
    · simp only [mem_ofPred_eq, mem_inter_iff, hω, false_and]
  refine ⟨Ω, hΩm, hΩae, ?_, ?_⟩
  · change MeasurableSet {z : Config × Slope | z.1 ∈ Ω ∧ z ∈ I true}
    rw [heq true]
    exact hspm.inter (hTm true)
  · change MeasurableSet {z : Config × Slope | z.1 ∈ Ω ∧ z ∈ I false}
    rw [heq false]
    exact hspm.inter (hTm false)

end AhlbergHoffman.A2.PartF
