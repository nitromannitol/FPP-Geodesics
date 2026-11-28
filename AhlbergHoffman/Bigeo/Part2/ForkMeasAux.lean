/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Core
public import AhlbergHoffman.Bigeo.Part2.LabelMeasAux2
public import AhlbergHoffman.Bigeo.Part2.LabelMeasAux3
public import AhlbergHoffman.Infra.Analytic.NullMeasurable

/-!
# Helpers for P2-05: fork events are universally measurable

A fork event is the projection to `Config` of a Borel subset of `Config × paths × paths`
(`labelOf`, rays, bigeodesics and arcs are Borel by the label-measurability library); projections of Borel
sets of products of Polish spaces are null-measurable.
-/

@[expose] public section

open Filter Set MeasureTheory
open scoped Topology NNReal

namespace AhlbergHoffman.Bigeo.Part2

local instance instPolishPathPair : PolishSpace ((ℤ → ℤ × ℤ) × (ℤ → ℤ × ℤ)) :=
  { toSecondCountableTopology := inferInstance, toIsCompletelyMetrizableSpace := inferInstance }

local instance instBorelPathPair : BorelSpace ((ℤ → ℤ × ℤ) × (ℤ → ℤ × ℤ)) := Prod.borelSpace

variable {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)}

/-- The generic fork predicate: two self-avoiding bigeodesics with a common label (seen through the
involution `ε` and the arm map `arm`) in the arc, subject to the extra path condition `E`. -/
def GenFork (J : Chart μ D₀) (arm : (ℤ → ℤ × ℤ) → ℕ → ℤ × ℤ) (ε : (Plane →L[ℝ] ℝ) → (Plane →L[ℝ] ℝ))
    (E : (ℤ → ℤ × ℤ) → (ℤ → ℤ × ℤ) → Prop) (ω : Config) : Prop :=
  ∃ p q : ℤ → ℤ × ℤ, Function.Injective p ∧ IsBigeodesic ω p ∧ Function.Injective q ∧
    IsBigeodesic ω q ∧
    (∃ ρ ∈ J.arc, BusemannLinearTo ω (arm p) (ε ρ) ∧ BusemannLinearTo ω (arm q) (ε ρ)) ∧ E p q

theorem measurable_upperArm : Measurable (upperArm : (ℤ → ℤ × ℤ) → ℕ → ℤ × ℤ) :=
  measurable_pi_iff.2 fun _ => measurable_pi_apply _

theorem measurable_lowerArm : Measurable (lowerArm : (ℤ → ℤ × ℤ) → ℕ → ℤ × ℤ) :=
  measurable_pi_iff.2 fun _ => measurable_pi_apply _

theorem genFork_iff (J : Chart μ D₀) (arm : (ℤ → ℤ × ℤ) → ℕ → ℤ × ℤ)
    (harm : ∀ {ω : Config} {p : ℤ → ℤ × ℤ}, IsBigeodesic ω p → IsRay ω (arm p))
    (ε : (Plane →L[ℝ] ℝ) → (Plane →L[ℝ] ℝ)) (hε : ∀ ρ, ε (ε ρ) = ρ)
    (E : (ℤ → ℤ × ℤ) → (ℤ → ℤ × ℤ) → Prop) (ω : Config) :
    GenFork J arm ε E ω ↔ ∃ p q : ℤ → ℤ × ℤ, Function.Injective p ∧ IsBigeodesic ω p ∧
      Function.Injective q ∧ IsBigeodesic ω q ∧
      (IsRay ω (arm p) ∧ BusemannLinearTo ω (arm p) (labelOf ω (arm p))) ∧
      (IsRay ω (arm q) ∧ BusemannLinearTo ω (arm q) (labelOf ω (arm q))) ∧
      labelOf ω (arm p) = labelOf ω (arm q) ∧ ε (labelOf ω (arm p)) ∈ J.arc ∧ E p q := by
  constructor
  · rintro ⟨p, q, h1, h2, h3, h4, ⟨ρ, hρ, hp, hq⟩, hE⟩
    have hrp := harm h2
    have hrq := harm h4
    obtain ⟨ep, bp⟩ := (busemannLinearTo_iff_labelOf hrp).1 hp
    obtain ⟨eq', bq⟩ := (busemannLinearTo_iff_labelOf hrq).1 hq
    refine ⟨p, q, h1, h2, h3, h4, ⟨hrp, bp⟩, ⟨hrq, bq⟩, ep.symm.trans eq', ?_, hE⟩
    rw [← ep, hε]; exact hρ
  · rintro ⟨p, q, h1, h2, h3, h4, ⟨hrp, bp⟩, ⟨hrq, bq⟩, hl, hA, hE⟩
    refine ⟨p, q, h1, h2, h3, h4, ⟨ε (labelOf ω (arm p)), hA, ?_, ?_⟩, hE⟩
    · rw [hε]; exact bp
    · rw [hε, hl]; exact bq

theorem measurableSet_genFork_set (J : Chart μ D₀) (arm : (ℤ → ℤ × ℤ) → ℕ → ℤ × ℤ)
    (harm : Measurable arm)
    (ε : (Plane →L[ℝ] ℝ) → (Plane →L[ℝ] ℝ)) (hε : Continuous ε)
    (E : (ℤ → ℤ × ℤ) → (ℤ → ℤ × ℤ) → Prop)
    (hE : MeasurableSet {pq : (ℤ → ℤ × ℤ) × (ℤ → ℤ × ℤ) | E pq.1 pq.2}) :
    MeasurableSet {x : Config × ((ℤ → ℤ × ℤ) × (ℤ → ℤ × ℤ)) |
      Function.Injective x.2.1 ∧ IsBigeodesic x.1 x.2.1 ∧
      Function.Injective x.2.2 ∧ IsBigeodesic x.1 x.2.2 ∧
      (IsRay x.1 (arm x.2.1) ∧ BusemannLinearTo x.1 (arm x.2.1) (labelOf x.1 (arm x.2.1))) ∧
      (IsRay x.1 (arm x.2.2) ∧ BusemannLinearTo x.1 (arm x.2.2) (labelOf x.1 (arm x.2.2))) ∧
      labelOf x.1 (arm x.2.1) = labelOf x.1 (arm x.2.2) ∧ ε (labelOf x.1 (arm x.2.1)) ∈ J.arc ∧
      E x.2.1 x.2.2} := by
  -- the two projections to `Config × paths`
  have mp : Measurable fun x : Config × ((ℤ → ℤ × ℤ) × (ℤ → ℤ × ℤ)) => (x.1, x.2.1) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have mq : Measurable fun x : Config × ((ℤ → ℤ × ℤ) × (ℤ → ℤ × ℤ)) => (x.1, x.2.2) :=
    measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  have ap : Measurable fun x : Config × ((ℤ → ℤ × ℤ) × (ℤ → ℤ × ℤ)) => (x.1, arm x.2.1) :=
    measurable_fst.prodMk (harm.comp (measurable_fst.comp measurable_snd))
  have aq : Measurable fun x : Config × ((ℤ → ℤ × ℤ) × (ℤ → ℤ × ℤ)) => (x.1, arm x.2.2) :=
    measurable_fst.prodMk (harm.comp (measurable_snd.comp measurable_snd))
  have lp : Measurable fun x : Config × ((ℤ → ℤ × ℤ) × (ℤ → ℤ × ℤ)) => labelOf x.1 (arm x.2.1) :=
    Measurable.comp (g := fun p : Config × (ℕ → ℤ × ℤ) => labelOf p.1 p.2)
      (f := fun x : Config × ((ℤ → ℤ × ℤ) × (ℤ → ℤ × ℤ)) => (x.1, arm x.2.1)) measurable_labelOf ap
  have lq : Measurable fun x : Config × ((ℤ → ℤ × ℤ) × (ℤ → ℤ × ℤ)) => labelOf x.1 (arm x.2.2) :=
    Measurable.comp (g := fun p : Config × (ℕ → ℤ × ℤ) => labelOf p.1 p.2)
      (f := fun x : Config × ((ℤ → ℤ × ℤ) × (ℤ → ℤ × ℤ)) => (x.1, arm x.2.2)) measurable_labelOf aq
  have s1 : MeasurableSet {x : Config × ((ℤ → ℤ × ℤ) × (ℤ → ℤ × ℤ)) | Function.Injective x.2.1} :=
    measurableSet_injective.preimage (measurable_fst.comp measurable_snd)
  have s2 : MeasurableSet {x : Config × ((ℤ → ℤ × ℤ) × (ℤ → ℤ × ℤ)) | IsBigeodesic x.1 x.2.1} :=
    measurableSet_isBigeodesic.preimage mp
  have s3 : MeasurableSet {x : Config × ((ℤ → ℤ × ℤ) × (ℤ → ℤ × ℤ)) | Function.Injective x.2.2} :=
    measurableSet_injective.preimage (measurable_snd.comp measurable_snd)
  have s4 : MeasurableSet {x : Config × ((ℤ → ℤ × ℤ) × (ℤ → ℤ × ℤ)) | IsBigeodesic x.1 x.2.2} :=
    measurableSet_isBigeodesic.preimage mq
  have s5 : MeasurableSet {x : Config × ((ℤ → ℤ × ℤ) × (ℤ → ℤ × ℤ)) |
      IsRay x.1 (arm x.2.1) ∧ BusemannLinearTo x.1 (arm x.2.1) (labelOf x.1 (arm x.2.1))} :=
    measurableSet_rayLinear.preimage ap
  have s6 : MeasurableSet {x : Config × ((ℤ → ℤ × ℤ) × (ℤ → ℤ × ℤ)) |
      IsRay x.1 (arm x.2.2) ∧ BusemannLinearTo x.1 (arm x.2.2) (labelOf x.1 (arm x.2.2))} :=
    measurableSet_rayLinear.preimage aq
  have s7 : MeasurableSet {x : Config × ((ℤ → ℤ × ℤ) × (ℤ → ℤ × ℤ)) |
      labelOf x.1 (arm x.2.1) = labelOf x.1 (arm x.2.2)} :=
    measurableSet_eq_fun lp lq
  have s8 : MeasurableSet {x : Config × ((ℤ → ℤ × ℤ) × (ℤ → ℤ × ℤ)) |
      ε (labelOf x.1 (arm x.2.1)) ∈ J.arc} :=
    (measurableSet_arc J).preimage (hε.measurable.comp lp)
  have s9 : MeasurableSet {x : Config × ((ℤ → ℤ × ℤ) × (ℤ → ℤ × ℤ)) | E x.2.1 x.2.2} :=
    hE.preimage measurable_snd
  simp only [ofPred_and]
  exact s1.inter (s2.inter (s3.inter (s4.inter (s5.inter (s6.inter (s7.inter (s8.inter s9)))))))

theorem nullMeasurableSet_genFork (J : Chart μ D₀) (arm : (ℤ → ℤ × ℤ) → ℕ → ℤ × ℤ)
    (harm : Measurable arm)
    (hr : ∀ {ω : Config} {p : ℤ → ℤ × ℤ}, IsBigeodesic ω p → IsRay ω (arm p))
    (ε : (Plane →L[ℝ] ℝ) → (Plane →L[ℝ] ℝ)) (hε : Continuous ε) (hεε : ∀ ρ, ε (ε ρ) = ρ)
    (E : (ℤ → ℤ × ℤ) → (ℤ → ℤ × ℤ) → Prop)
    (hE : MeasurableSet {pq : (ℤ → ℤ × ℤ) × (ℤ → ℤ × ℤ) | E pq.1 pq.2})
    (P : Measure Config) [SFinite P] :
    NullMeasurableSet {ω | GenFork J arm ε E ω} P := by
  have h := nullMeasurableSet_image_fst (measurableSet_genFork_set J arm harm ε hε E hE) P
  convert h using 1
  ext ω
  rw [Set.mem_ofPred_eq, genFork_iff J arm hr ε hεε E ω]
  simp only [Set.mem_image, Set.mem_ofPred_eq, Prod.exists]
  constructor
  · rintro ⟨p, q, h⟩; exact ⟨ω, p, q, h, rfl⟩
  · rintro ⟨_, p, q, h, rfl⟩; exact ⟨p, q, h⟩

theorem measurableSet_pair_eq (n : ℤ) :
    MeasurableSet {pq : (ℤ → ℤ × ℤ) × (ℤ → ℤ × ℤ) | pq.1 n = pq.2 n} :=
  measurableSet_eq_fun ((measurable_pi_apply n).comp measurable_fst)
    ((measurable_pi_apply n).comp measurable_snd)

theorem measurableSet_forkE (x : ℤ × ℤ) (i : ℤ) (s : Set ℤ) :
    MeasurableSet {pq : (ℤ → ℤ × ℤ) × (ℤ → ℤ × ℤ) |
      (∀ n : ℤ, n ∈ s → pq.1 n = pq.2 n) ∧ pq.1 0 = x ∧ pq.1 i ≠ pq.2 i} := by
  have h1 : MeasurableSet {pq : (ℤ → ℤ × ℤ) × (ℤ → ℤ × ℤ) | ∀ n : ℤ, n ∈ s → pq.1 n = pq.2 n} := by
    have : {pq : (ℤ → ℤ × ℤ) × (ℤ → ℤ × ℤ) | ∀ n : ℤ, n ∈ s → pq.1 n = pq.2 n} =
        ⋂ n : ℤ, {pq | n ∈ s → pq.1 n = pq.2 n} := by
      ext pq; simp
    rw [this]
    refine MeasurableSet.iInter fun n => ?_
    by_cases hn : n ∈ s
    · simpa [hn] using measurableSet_pair_eq n
    · simp [hn]
  have h2 : MeasurableSet {pq : (ℤ → ℤ × ℤ) × (ℤ → ℤ × ℤ) | pq.1 0 = x} :=
    (measurableSet_singleton x).preimage ((measurable_pi_apply 0).comp measurable_fst)
  have h3 : MeasurableSet {pq : (ℤ → ℤ × ℤ) × (ℤ → ℤ × ℤ) | pq.1 i ≠ pq.2 i} :=
    (measurableSet_pair_eq i).compl
  simp only [ofPred_and]
  exact h1.inter (h2.inter h3)

theorem nullMeasurableSet_isUpperFork (J : Chart μ D₀) (x : ℤ × ℤ) (P : Measure Config) [SFinite P] :
    NullMeasurableSet {ω | IsUpperFork J ω x} P :=
  nullMeasurableSet_genFork J upperArm measurable_upperArm (fun h => isRay_upperArm h) id
    continuous_id (fun _ => rfl) (fun p q => (∀ n : ℤ, n ≤ 0 → p n = q n) ∧ p 0 = x ∧ p 1 ≠ q 1)
    (measurableSet_forkE x 1 {n | n ≤ 0}) P

theorem nullMeasurableSet_isLowerFork (J : Chart μ D₀) (x : ℤ × ℤ) (P : Measure Config) [SFinite P] :
    NullMeasurableSet {ω | IsLowerFork J ω x} P :=
  nullMeasurableSet_genFork J lowerArm measurable_lowerArm (fun h => isRay_lowerArm h) (fun ρ => -ρ)
    continuous_neg neg_neg (fun p q => (∀ n : ℤ, 0 ≤ n → p n = q n) ∧ p 0 = x ∧ p (-1) ≠ q (-1))
    (measurableSet_forkE x (-1) {n | 0 ≤ n}) P

end AhlbergHoffman.Bigeo.Part2
