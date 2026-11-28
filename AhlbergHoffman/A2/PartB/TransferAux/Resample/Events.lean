/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core
public import AhlbergHoffman.Infra.Shape.Cylinder
public import AhlbergHoffman.R418.Metric.PathEdges
public import AhlbergHoffman.R418.Trap.Walk
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Measurability of the relations used in the resampling argument

All path and prefix quantifiers in these relations are countable. A bad
prefix limit is an analytic projection of a Borel relation; it is not
asserted to be Borel merely because its defining relation is Borel.
-/

@[expose] public section

open MeasureTheory Filter Set

namespace AhlbergHoffman.A2.PartB.Transfer

section Measurability

variable {α : Type*} [MeasurableSpace α]

theorem measurableSet_all {ι : Type*} [Countable ι] {p : ι → α → Prop}
    (hp : ∀ i, MeasurableSet {z | p i z}) : MeasurableSet {z | ∀ i, p i z} := by
  simpa only [ofPred_forall] using MeasurableSet.iInter hp

theorem measurableSet_some {ι : Type*} [Countable ι] {p : ι → α → Prop}
    (hp : ∀ i, MeasurableSet {z | p i z}) : MeasurableSet {z | ∃ i, p i z} := by
  simpa only [ofPred_exists] using MeasurableSet.iUnion hp

theorem measurableSet_pred {β : Type*} [MeasurableSpace β] [Countable β]
    [MeasurableSingletonClass β] {f : α → β} (hf : Measurable f) (p : β → Prop) :
    MeasurableSet {z | p (f z)} :=
  (Set.to_countable {b | p b}).measurableSet.preimage hf

theorem measurableSet_const_pred (p : Prop) : MeasurableSet {_z : α | p} := by
  by_cases hp : p <;> simp only [hp, ofPred_true, ofPred_false,
    MeasurableSet.univ, MeasurableSet.empty]

theorem measurableSet_imp {p q : α → Prop} (hp : MeasurableSet {z | p z})
    (hq : MeasurableSet {z | q z}) : MeasurableSet {z | p z → q z} := by
  simpa only [imp_iff_not_or, ofPred_or, ← Set.compl_ofPred] using hp.compl.union hq

theorem measurableSet_agreeUpTo {g h : α → ℕ → ℤ × ℤ}
    (hg : Measurable g) (hh : Measurable h) (m : ℕ) :
    MeasurableSet {z | AgreeUpTo (g z) (h z) m} := by
  apply measurableSet_all
  intro i
  exact measurableSet_imp (measurableSet_const_pred (i ≤ m))
    (measurableSet_eq_fun ((measurable_pi_apply i).comp hg) ((measurable_pi_apply i).comp hh))

theorem measurableSet_coalesce {g h : α → ℕ → ℤ × ℤ}
    (hg : Measurable g) (hh : Measurable h) :
    MeasurableSet {z | Coalesce (g z) (h z)} := by
  apply measurableSet_some
  intro i
  apply measurableSet_some
  intro j
  apply measurableSet_all
  intro n
  exact measurableSet_eq_fun ((measurable_pi_apply (i + n)).comp hg)
    ((measurable_pi_apply (j + n)).comp hh)

theorem measurableSet_isLastVisit {g : α → ℕ → ℤ × ℤ}
    (hg : Measurable g) (n k : ℕ) : MeasurableSet {z | IsLastVisit (g z) n k} := by
  apply MeasurableSet.inter
  · exact measurableSet_pred ((measurable_pi_apply k).comp hg) (fun y : ℤ × ℤ => max |y.1| |y.2| ≤ (n : ℤ))
  · apply measurableSet_all
    intro j
    exact measurableSet_imp (measurableSet_const_pred (k < j))
      (measurableSet_pred ((measurable_pi_apply j).comp hg) (fun y : ℤ × ℤ => (n : ℤ) < max |y.1| |y.2|))

theorem measurableSet_endsCCW {g h k : α → ℕ → ℤ × ℤ}
    (hg : Measurable g) (hh : Measurable h) (hk : Measurable k) :
    MeasurableSet {z | EndsCCW (g z) (h z) (k z)} := by
  simp only [EndsCCW, eventually_atTop]
  apply measurableSet_some
  intro N
  apply measurableSet_all
  intro n
  apply measurableSet_imp (measurableSet_const_pred (N ≤ n))
  apply measurableSet_some
  intro i
  apply measurableSet_some
  intro j
  apply measurableSet_some
  intro l
  refine (measurableSet_isLastVisit hg n i).inter
    ((measurableSet_isLastVisit hh n j).inter ((measurableSet_isLastVisit hk n l).inter ?_))
  exact measurableSet_pred
    (((measurable_pi_apply i).comp hg).prodMk
      (((measurable_pi_apply j).comp hh).prodMk ((measurable_pi_apply l).comp hk)))
    (fun z : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) =>
      ArgCCW ⟨z.1.1, z.1.2⟩ ⟨z.2.1.1, z.2.1.2⟩ ⟨z.2.2.1, z.2.2.2⟩)

theorem measurableSet_isGeodesic {w : α → Config} (hw : Measurable w)
    {u v : ℤ × ℤ} (p : grid.Walk u v) : MeasurableSet {z | IsGeodesic (w z) p} :=
  measurableSet_eq_fun ((Shape.measurable_walkCost p).comp hw)
    ((Shape.measurable_passageTime u v).comp hw)

private theorem measurableSet_walk_agrees {k : α → ℕ → ℤ × ℤ} (hk : Measurable k)
    {u v : ℤ × ℤ} (p : grid.Walk u v) (m : ℕ) :
    MeasurableSet {z | ∀ i ≤ m, p.getVert i = k z i} := by
  apply measurableSet_all
  intro i
  exact measurableSet_imp (measurableSet_const_pred (i ≤ m))
    (measurableSet_eq_fun measurable_const ((measurable_pi_apply i).comp hk))

theorem measurableSet_prefixLimit {w : α → Config} {h k : α → ℕ → ℤ × ℤ}
    (hw : Measurable w) (hh : Measurable h) (hk : Measurable k) (x : ℤ × ℤ) :
    MeasurableSet {z | IsGeodesicPrefixLimit (w z) x (h z) (k z)} := by
  have heq (z : α) : IsGeodesicPrefixLimit (w z) x (h z) (k z) ↔
      ∀ m N : ℕ, ∃ j ≥ N, ∃ y : ℤ × ℤ, ∃ p : grid.Walk x y,
        h z j = y ∧ IsGeodesic (w z) p ∧ m < p.length ∧
          ∀ i ≤ m, p.getVert i = k z i := by
    simp only [IsGeodesicPrefixLimit, frequently_atTop]
    constructor
    · intro H m N
      obtain ⟨j, hj, p, hp, hlen, hagree⟩ := H m N
      exact ⟨j, hj, h z j, p, rfl, hp, hlen, hagree⟩
    · intro H m N
      obtain ⟨j, hj, y, p, hy, hp, hlen, hagree⟩ := H m N
      subst y
      exact ⟨j, hj, p, hp, hlen, hagree⟩
  simp_rw [heq]
  apply measurableSet_all
  intro m
  apply measurableSet_all
  intro N
  apply measurableSet_some
  intro j
  refine (measurableSet_const_pred (N ≤ j)).inter ?_
  apply measurableSet_some
  intro y
  apply measurableSet_some
  intro p
  exact (measurableSet_eq_fun ((measurable_pi_apply j).comp hh) measurable_const).inter
    ((measurableSet_isGeodesic hw p).inter
      ((measurableSet_const_pred (m < p.length)).inter (measurableSet_walk_agrees hk p m)))

theorem measurableSet_mem_rays {w : α → Config} {h : α → ℕ → ℤ × ℤ}
    (hw : Measurable w) (hh : Measurable h) (v : ℤ × ℤ) :
    MeasurableSet {z | h z ∈ rays (w z) v} := by
  have heq (z : α) : h z ∈ rays (w z) v ↔ ∀ m : ℕ,
      ∃ y : ℤ × ℤ, ∃ p : grid.Walk v y, IsGeodesic (w z) p ∧ m ≤ p.length ∧
        ∀ i ≤ m, p.getVert i = h z i := by
    constructor
    · intro hr m
      obtain ⟨p, hp, hlen, hagree⟩ := R418.Trap.exists_walk_of_ray hr m
      exact ⟨h z m, p, hp, hlen.ge, hagree⟩
    · exact R418.Trap.mem_rays_of_approx
  simp_rw [heq]
  apply measurableSet_all
  intro m
  apply measurableSet_some
  intro y
  apply measurableSet_some
  intro p
  exact (measurableSet_isGeodesic hw p).inter
    ((measurableSet_const_pred (m ≤ p.length)).inter (measurableSet_walk_agrees hh p m))

/-- Passage time with measurable, countably valued endpoints. -/
theorem measurable_passageTime_selected {w : α → Config} {u v : α → ℤ × ℤ}
    (hw : Measurable w) (hu : Measurable u) (hv : Measurable v) :
    Measurable (fun z => passageTime (w z) (u z) (v z)) := by
  have hm : Measurable (fun z : Config × ((ℤ × ℤ) × (ℤ × ℤ)) =>
      passageTime z.1 z.2.1 z.2.2) :=
    measurable_from_prod_countable_left fun p => Shape.measurable_passageTime p.1 p.2
  exact hm.comp (hw.prodMk (hu.prodMk hv))

/-- A vertex lies on a finite geodesic to a measurable endpoint. -/
theorem measurableSet_mem_geoSet_selected {w : α → Config} {v : α → ℤ × ℤ}
    (hw : Measurable w) (hv : Measurable v) (u z : ℤ × ℤ) :
    MeasurableSet {a | z ∈ geoSet (w a) u (v a)} := by
  have heq (a : α) : z ∈ geoSet (w a) u (v a) ↔
      ∃ y : ℤ × ℤ, v a = y ∧ ∃ p : grid.Walk u y, IsGeodesic (w a) p ∧ z ∈ p.support := by
    constructor
    · rintro ⟨p, hp, hz⟩
      exact ⟨v a, rfl, p, hp, hz⟩
    · rintro ⟨y, rfl, p, hp, hz⟩
      exact ⟨p, hp, hz⟩
  simp_rw [heq]
  apply measurableSet_some
  intro y
  refine (measurableSet_eq_fun hv measurable_const).inter ?_
  apply measurableSet_some
  intro p
  exact (measurableSet_isGeodesic hw p).inter (measurableSet_const_pred (z ∈ p.support))

end Measurability

/-- Existence of a bad limit for a fixed measurable selected ray is an
analytic set. No measurability of this projection is assumed. -/
theorem analyticSet_badPrefixLimit {h E : Config → ℕ → ℤ × ℤ}
    (hh : Measurable h) (hE : Measurable E) (x : ℤ × ℤ) :
    AnalyticSet {ω | ∃ k, IsGeodesicPrefixLimit ω x (h ω) k ∧
      ¬ (Coalesce k (h ω) ∨ Coalesce k (E ω) ∨ EndsCCW (E ω) k (h ω))} := by
  let S : Set (Config × (ℕ → ℤ × ℤ)) := {z | IsGeodesicPrefixLimit z.1 x (h z.1) z.2 ∧
    ¬ (Coalesce z.2 (h z.1) ∨ Coalesce z.2 (E z.1) ∨ EndsCCW (E z.1) z.2 (h z.1))}
  have hS : MeasurableSet S :=
    (measurableSet_prefixLimit measurable_fst (hh.comp measurable_fst) measurable_snd x).inter
      ((measurableSet_coalesce measurable_snd (hh.comp measurable_fst)).union
        ((measurableSet_coalesce measurable_snd (hE.comp measurable_fst)).union
          (measurableSet_endsCCW (hE.comp measurable_fst) measurable_snd
            (hh.comp measurable_fst)))).compl
  convert hS.analyticSet_image measurable_fst using 1
  ext ω
  simp only [S, mem_ofPred_eq, mem_image, Prod.exists, exists_and_right,
    exists_eq_right]

/-- Existence of a bad limit for a fixed measurable selected ray is an
analytic set. No measurability of this projection is assumed. -/
theorem analyticSet_badMaximumPrefixLimit {h E : Config → ℕ → ℤ × ℤ}
    (hh : Measurable h) (hE : Measurable E) (x : ℤ × ℤ) :
    AnalyticSet {ω | ∃ k, IsGeodesicPrefixLimit ω x (h ω) k ∧
      ¬ (Coalesce k (h ω) ∨ Coalesce k (E ω) ∨ EndsCCW (E ω) (h ω) k)} := by
  let S : Set (Config × (ℕ → ℤ × ℤ)) := {z | IsGeodesicPrefixLimit z.1 x (h z.1) z.2 ∧
    ¬ (Coalesce z.2 (h z.1) ∨ Coalesce z.2 (E z.1) ∨ EndsCCW (E z.1) (h z.1) z.2)}
  have hS : MeasurableSet S :=
    (measurableSet_prefixLimit measurable_fst (hh.comp measurable_fst) measurable_snd x).inter
      ((measurableSet_coalesce measurable_snd (hh.comp measurable_fst)).union
        ((measurableSet_coalesce measurable_snd (hE.comp measurable_fst)).union
          (measurableSet_endsCCW (hE.comp measurable_fst) (hh.comp measurable_fst)
            measurable_snd))).compl
  convert hS.analyticSet_image measurable_fst using 1
  ext ω
  simp only [S, mem_ofPred_eq, mem_image, Prod.exists, exists_and_right,
    exists_eq_right]

end AhlbergHoffman.A2.PartB.Transfer
