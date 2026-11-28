/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Infra.FlowValue

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartD.Route.Psi.Bracketing.Geometry
public import AhlbergHoffman.A2.PartD.Route.Psi.S11S13

/-!
# The measurable flow label from pairwise equality (stabilization-only variant)

Variant of the construction of the measurable flow label whose only stabilization input is the
constancy of the flow on the edges `e⃗_n(g)`, `n ≥ k`, of `k`-good rays, not the full event `StabGood`. A countable
supremum gives a Borel label with values in `[0,1]` everywhere. Pairwise equality identifies every admissible
term with every good interior ray. Translation of good rays gives invariance without requiring the flow law
to be stationary or the stabilization event to be invariant.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped unitInterval

namespace AhlbergHoffman.A2.PartD

private def collapse_labelCode (Ga Gb Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (gmax : ℤ × ℤ → List (ℤ × ℤ) → Config → ℕ → ℤ × ℤ)
    (x : ℤ × ℤ) (Q : List (ℤ × ℤ)) (ω : Config) : Prop :=
  1 ≤ Q.length ∧ (cyl ω x Q).Nonempty ∧ Q ≠ pathPrefix (Gm ω x) Q.length ∧
    EndsCCW (Ga ω x) (gmax x Q ω) (Gb ω x)

open Classical in
private noncomputable def collapse_label (Ga Gb Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (gmax : ℤ × ℤ → List (ℤ × ℤ) → Config → ℕ → ℤ × ℤ) (p : Config × FlowSpace) : ℝ :=
  ⨆ Q : List (ℤ × ℤ), if collapse_labelCode Ga Gb Gm gmax 0 Q p.1 then
    (step1FlowAt p.2 0 ((gmax 0 Q p.1) (Q.length - 1), (gmax 0 Q p.1) Q.length)) else 0

open Classical in
private theorem collapse_label_term_bounds (Ga Gb Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (gmax : ℤ × ℤ → List (ℤ × ℤ) → Config → ℕ → ℤ × ℤ) (p : Config × FlowSpace)
    (Q : List (ℤ × ℤ)) :
    (if collapse_labelCode Ga Gb Gm gmax 0 Q p.1 then
      (step1FlowAt p.2 0 ((gmax 0 Q p.1) (Q.length - 1), (gmax 0 Q p.1) Q.length)) else 0) ∈ Icc (0 : ℝ) 1 := by
  classical
  split_ifs
  · exact flowValue_mem_Icc _ _ _ _
  · exact ⟨le_rfl, zero_le_one⟩

private theorem collapse_label_bounds (Ga Gb Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (gmax : ℤ × ℤ → List (ℤ × ℤ) → Config → ℕ → ℤ × ℤ) (p : Config × FlowSpace) :
    collapse_label Ga Gb Gm gmax p ∈ Icc (0 : ℝ) 1 := by
  classical
  unfold collapse_label
  have hb := collapse_label_term_bounds Ga Gb Gm gmax p
  have hbd : BddAbove (range fun Q : List (ℤ × ℤ) =>
      if collapse_labelCode Ga Gb Gm gmax 0 Q p.1 then
        (step1FlowAt p.2 0 ((gmax 0 Q p.1) (Q.length - 1), (gmax 0 Q p.1) Q.length)) else 0) := ⟨1, by rintro _ ⟨Q, rfl⟩; exact (hb Q).2⟩
  exact ⟨(hb []).1.trans (le_ciSup hbd []), ciSup_le fun Q => (hb Q).2⟩

private theorem collapse_label_eq (Ga Gb Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (gmax : ℤ × ℤ → List (ℤ × ℤ) → Config → ℕ → ℤ × ℤ) (p : Config × FlowSpace)
    {c : ℝ} (hc : 0 ≤ c) (hex : ∃ Q, collapse_labelCode Ga Gb Gm gmax 0 Q p.1)
    (heq : ∀ Q, collapse_labelCode Ga Gb Gm gmax 0 Q p.1 →
      (step1FlowAt p.2 0 ((gmax 0 Q p.1) (Q.length - 1), (gmax 0 Q p.1) Q.length)) = c) : collapse_label Ga Gb Gm gmax p = c := by
  classical
  unfold collapse_label
  have hbd : BddAbove (range fun Q : List (ℤ × ℤ) =>
      if collapse_labelCode Ga Gb Gm gmax 0 Q p.1 then
        (step1FlowAt p.2 0 ((gmax 0 Q p.1) (Q.length - 1), (gmax 0 Q p.1) Q.length)) else 0) :=
    ⟨1, by rintro _ ⟨Q, rfl⟩; exact (collapse_label_term_bounds Ga Gb Gm gmax p Q).2⟩
  refine le_antisymm (ciSup_le fun Q => ?_) ?_
  · split_ifs with hQ
    · exact (heq Q hQ).le
    · exact hc
  · obtain ⟨Q, hQ⟩ := hex
    have ht := le_ciSup hbd Q
    simpa only [ite_eq_left hQ, heq Q hQ] using ht

theorem exists_flowLabel_of_pairwise_stab (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b)
    {Ga Gb Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b) (hGm : IsCanonicalFamily P Gm (-a))
    (hne : ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∃ g ∈ rays ω x, EndsCCW (Ga ω x) g (Gb ω x))
    (gmax : ℤ × ℤ → List (ℤ × ℤ) → Config → ℕ → ℤ × ℤ)
    (hgm : ∀ v Q k, Measurable fun ω => gmax v Q ω k)
    (hgmax : ∀ᵐ ω ∂P, ∀ (v : ℤ × ℤ) (Q : List (ℤ × ℤ)), (cyl ω v Q).Nonempty →
      Q ≠ pathPrefix (Gm ω v) Q.length →
      gmax v Q ω ∈ cyl ω v Q ∧ ∀ g ∈ cyl ω v Q, EndsLE (Gm ω v) g (gmax v Q ω))
    (ν : ProbabilityMeasure (Config × FlowSpace))
    (hνP : (ν : Measure (Config × FlowSpace)).map Prod.fst = P)
    (hstab : ∀ᵐ p ∂(ν : Measure (Config × FlowSpace)), ∀ (u : ℤ × ℤ) (k : ℕ) (g : ℕ → ℤ × ℤ), 1 ≤ k →
      IsGoodRay (Gm p.1 u) p.1 u k g → EndsCCW (Ga p.1 u) g (Gb p.1 u) → ∀ n, k ≤ n →
        step1FlowAt p.2 u (g (n - 1), g n) = step1FlowAt p.2 u (g (k - 1), g k))
    (hpair : ∀ᵐ p ∂(ν : Measure (Config × FlowSpace)), ∀ (u v : ℤ × ℤ) (k k' : ℕ)
      (g g' : ℕ → ℤ × ℤ), 1 ≤ k → 1 ≤ k' → IsGoodRay (Gm p.1 u) p.1 u k g →
      EndsCCW (Ga p.1 u) g (Gb p.1 u) → IsGoodRay (Gm p.1 v) p.1 v k' g' →
      EndsCCW (Ga p.1 v) g' (Gb p.1 v) → (step1FlowAt p.2 u (g (k - 1), g k)) = (step1FlowAt p.2 v (g' (k' - 1), g' k'))) :
    ∃ Ψ : Config × FlowSpace → ℝ, Measurable Ψ ∧ (∀ p, Ψ p ∈ Icc (0 : ℝ) 1) ∧
      (∀ z : ℤ × ℤ, (fun p => Ψ (latticeShift z p.1, flowShift z p.2))
        =ᵐ[(ν : Measure (Config × FlowSpace))] Ψ) ∧
      (∀ᵐ p ∂(ν : Measure (Config × FlowSpace)), FlowAgrees Gm Ga Gb Ψ p) ∧
      ∀ᵐ p ∂(ν : Measure (Config × FlowSpace)), ∀ (k : ℕ) (g : ℕ → ℤ × ℤ), 1 ≤ k →
        IsGoodRay (Gm p.1 0) p.1 0 k g → EndsCCW (Ga p.1 0) g (Gb p.1 0) →
          Ψ p = (step1FlowAt p.2 0 (g (k - 1), g k)) := by
  classical
  let Ψ := collapse_label Ga Gb Gm gmax
  have hcm : ∀ Q, MeasurableSet {ω | collapse_labelCode Ga Gb Gm gmax 0 Q ω} := by
    intro Q
    have h1 := measurableSet_code Gm (fun x k =>
      (measurable_pi_apply k).comp ((measurable_pi_apply x).comp hGm.1.1)) 0 Q
    have h2 := PartA.measurableSet_endsCCW ((measurable_pi_apply 0).comp hGa.1.1)
      (measurable_pi_iff.2 (hgm 0 Q)) ((measurable_pi_apply 0).comp hGb.1.1)
    convert h1.inter h2 using 1
    ext ω
    simp only [collapse_labelCode, mem_inter_iff, mem_ofPred_eq, and_assoc, Function.comp_apply]
  have hΨm : Measurable Ψ := Measurable.iSup fun Q =>
    (s11_measurable_flowValue_comp measurable_snd (fun k => (hgm 0 Q k).comp measurable_fst)
      0 Q.length).ite ((hcm Q).preimage measurable_fst) measurable_const
  have hcodes : ∀ᵐ ω ∂P, ∀ x, ∃ Q, collapse_labelCode Ga Gb Gm gmax x Q ω := by
    filter_upwards [ae_exists_code_bracket P hP hab hGa hGb hGm gmax hgmax, hne] with ω hbr hn x
    obtain ⟨h, hh, hJh⟩ := hn x
    obtain ⟨Q, h1, h2, h3, h4, -⟩ := (hbr x h hh hJh).1
    exact ⟨Q, h1, h2, h3, h4⟩
  have hall : ∀ᵐ ω ∂P, ∀ z : ℤ × ℤ,
      (∀ x, ∃ Q, collapse_labelCode Ga Gb Gm gmax x Q (latticeShift z ω)) ∧
      (∀ v Q, (cyl (latticeShift z ω) v Q).Nonempty →
        Q ≠ pathPrefix (Gm (latticeShift z ω) v) Q.length →
        gmax v Q (latticeShift z ω) ∈ cyl (latticeShift z ω) v Q ∧
          ∀ g ∈ cyl (latticeShift z ω) v Q,
            EndsLE (Gm (latticeShift z ω) v) g (gmax v Q (latticeShift z ω))) :=
    ae_all_iff.2 fun z => (hP.ergodic.1 z).quasiMeasurePreserving.ae (hcodes.and hgmax)
  have hgoodcov := ae_isGoodRay_latticeShift_iff P hP hGm
  have hgapcov := ae_endsCCW_gap_latticeShift_iff P hP hGa hGb
  have hfull : ∀ᵐ p ∂(ν : Measure (Config × FlowSpace)),
      (∀ (u : ℤ × ℤ) (k : ℕ) (g : ℕ → ℤ × ℤ), 1 ≤ k →
        IsGoodRay (Gm p.1 u) p.1 u k g → EndsCCW (Ga p.1 u) g (Gb p.1 u) →
          Ψ p = (step1FlowAt p.2 u (g (k - 1), g k))) ∧
      (∀ z, Ψ (latticeShift z p.1, flowShift z p.2) = Ψ p) ∧ FlowAgrees Gm Ga Gb Ψ p := by
    have hlift := ae_of_ae_map measurable_fst.aemeasurable (by rw [hνP]; exact hall.and (hgoodcov.and hgapcov))
    filter_upwards [hlift, hpair, hstab] with p hp hpairs hst
    obtain ⟨hsh, hgc, hjc⟩ := hp
    have hbase := hsh 0
    simp only [latticeShift_zero] at hbase
    have hval : ∀ (u : ℤ × ℤ) (k : ℕ) (g : ℕ → ℤ × ℤ), 1 ≤ k →
        IsGoodRay (Gm p.1 u) p.1 u k g → EndsCCW (Ga p.1 u) g (Gb p.1 u) →
          Ψ p = (step1FlowAt p.2 u (g (k - 1), g k)) := by
      intro u k g hk hg hJ
      refine collapse_label_eq Ga Gb Gm gmax p (flowValue_mem_Icc p.2 u g k).1 (hbase.1 0) ?_
      intro Q hQ
      have hm := hbase.2 0 Q hQ.2.1 hQ.2.2.1
      exact hpairs 0 u Q.length k (gmax 0 Q p.1) g hQ.1 hk
        (isGoodRay_of_isMax hQ.2.2.1 hm.1 hm.2) hQ.2.2.2 hg hJ
    refine ⟨hval, ?_, ?_⟩
    · intro z
      refine collapse_label_eq Ga Gb Gm gmax (latticeShift z p.1, flowShift z p.2)
        (collapse_label_bounds Ga Gb Gm gmax p).1 ((hsh z).1 0) ?_
      intro Q hQ
      have hm := (hsh z).2 0 Q hQ.2.1 hQ.2.2.1
      have hg := isGoodRay_of_isMax hQ.2.2.1 hm.1 hm.2
      have hg' := (hgc z 0 Q.length (gmax 0 Q (latticeShift z p.1))).1 hg
      have hJ' := (hjc z 0 _ hg.1).1 hQ.2.2.2
      simp only [zero_add] at hg' hJ'
      rw [flowValue_flowShift, zero_add]
      exact (hval z Q.length _ hQ.1 hg' hJ').symm
    · intro u k g hg hJ n hkn e he
      have hk : 1 ≤ k := by
        by_contra hnot
        have hk0 : k = 0 := by omega
        exact hg.2.1 (by simp only [hk0, pathPrefix, List.range_zero, List.map_nil])
      have hadj : grid.Adj (g (n - 1)) (g n) := by simpa only [he] using e.2
      have hev : (p.2 u e : ℝ) = (step1FlowAt p.2 u (g (n - 1), g n)) := by
        unfold step1FlowAt
        rw [dite_eq_left hadj]
        exact congrArg (fun d : DirEdge => (p.2 u d : ℝ)) (Subtype.ext he)
      exact hev.trans ((hst u k g hk hg hJ n hkn).trans (hval u k g hk hg hJ).symm)
  exact ⟨Ψ, hΨm, collapse_label_bounds Ga Gb Gm gmax,
    fun z => hfull.mono fun _ h => h.2.1 z, hfull.mono fun _ h => h.2.2,
    hfull.mono fun _ h => h.1 0⟩

end AhlbergHoffman.A2.PartD
