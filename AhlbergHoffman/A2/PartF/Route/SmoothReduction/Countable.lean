/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.SmoothReduction
public import AhlbergHoffman.A2.PartF.Stmt.OneCornerPocket
public import AhlbergHoffman.A2.PartC.Barrier.SparseSlopes
public import AhlbergHoffman.A2.PartC.Barrier.SupportDirection
public import AhlbergHoffman.A2.Surface.Main.SlopeSetCompact
public import AhlbergHoffman.Infra.Convex.Countable
public import AhlbergHoffman.A2.PartA.LabelAuxOrder
public import Mathlib.Topology.Bases

/-!
# Countability of exceptional slopes

Distinct corners have disjoint
open normal arcs, so there are countably many corners. Each contributes at
most its two endpoint slopes and one interior slope. Flat slopes are countable
by planar convex geometry; adjoining the countable net preserves countability.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartF
open PartC PartC.Barrier

namespace SmoothReductionAux

/-- A strict interior support determines its boundary point uniquely. -/
theorem corner_eq_of_interior_support {μ : PlaneNorm} {p q : Plane}
    (hq : μ.1 q = 1) {r : Slope}
    (hr : r ∈ supportInterior μ p) (hrq : r ∈ supportSet μ q) : p = q := by
  obtain ⟨a, ha, b, hb, hab, s, t, hs, ht, hst, he⟩ :=
    exists_distinct_supports_openSegment hr
  have haq : a q ≤ 1 := by simpa only [hq] using Convex.IsSupporting.le μ.2 ha.1 q
  have hbq : b q ≤ 1 := by simpa only [hq] using Convex.IsSupporting.le μ.2 hb.1 q
  have hval : s * a q + t * b q = 1 := by
    have hh := congrArg (fun f : Slope => f q) he
    simpa only [add_apply, smul_apply, smul_eq_mul, hrq.2] using hh
  have ha1 : a q = 1 := by nlinarith only [haq, hbq, hs, ht, hst, hval]
  have hb1 : b q = 1 := by nlinarith only [haq, hbq, hs, ht, hst, hval]
  simpa only [one_smul] using (eq_smul_of_support_evals hab ha.2 hb.2 ha1 hb1).symm

/-- The open angular arc between the extreme supports is contained in the supporting interior. -/
theorem mem_supportInterior_of_corner_arc {μ : PlaneNorm} {p : Plane}
    (hp : μ.1 p = 1) {a b r : Slope}
    (ha : a ∈ (supportSet μ p).extremePoints ℝ)
    (hb : b ∈ (supportSet μ p).extremePoints ℝ)
    (hlt : cornerSupportParam p a < cornerSupportParam p b)
    (hr : IsSupporting μ r) (ho : SlopeCCW a r b) : r ∈ supportInterior μ p := by
  have hne : a ≠ b := fun he => (ne_of_lt hlt) (congrArg (cornerSupportParam p) he)
  have hmem := (mem_supportSet_of_slopeCCW hp ha.1 hb.1 hlt hr ho).1
  exact supportInterior_of_ne_extreme_endpoints hp ha hb hne hmem
    (PartA.slopeCCW_pairwise_ne ho).1.symm
    (PartA.slopeCCW_pairwise_ne ho).2.1

/-- There are only countably many corners of a planar norm ball. -/
theorem countable_isCorner (μ : PlaneNorm) : {p : Plane | IsCorner μ p}.Countable := by
  classical
  have : ProperSpace Slope := FiniteDimensional.proper_real _
  have : SecondCountableTopology Slope := secondCountable_of_proper
  let K := {p : Plane // IsCorner μ p}
  let S := {r : Slope // IsSupporting μ r}
  have hex (p : K) := exists_corner_support_extreme_endpoints p.2
  choose a b ha hb hlt hbounds using hex
  let U (p : K) : Set S := {r | SlopeCCW (a p) r.1 (b p)}
  have hopen (p : K) : IsOpen (U p) :=
    (PartA.isOpen_slopeCCW (a p) (b p)).preimage continuous_subtype_val
  have hnonempty (p : K) : (U p).Nonempty := by
    have hne : a p ≠ b p := fun he => (ne_of_lt (hlt p)) (congrArg (cornerSupportParam p.1) he)
    have hm := midpoint_mem_supportInterior p.2.1 (ha p).1 (hb p).1 hne
    exact ⟨⟨midpoint ℝ (a p) (b p), hm.1.1⟩,
      slopeCCW_corner_supportInterior p.2.1 (ha p).1 (hb p).1
        (fun r hr => (hbounds p r hr).1) (fun r hr => (hbounds p r hr).2)
        (ha p) (hb p) hm⟩
  have hdisjoint : Pairwise (fun p q => Disjoint (U p) (U q)) := by
    intro p q hpq
    rw [Set.disjoint_left]
    intro r hrp hrq
    have hip := mem_supportInterior_of_corner_arc p.2.1 (ha p) (hb p) (hlt p) r.2 hrp
    have hiq := mem_supportInterior_of_corner_arc q.2.1 (ha q) (hb q) (hlt q) r.2 hrq
    exact hpq (Subtype.ext (corner_eq_of_interior_support q.2.1 hip hiq.1))
  exact hdisjoint.countable_of_isOpen_disjoint hopen hnonempty

/-- Adding two endpoints to a subsingleton interior gives cardinality at most three. -/
theorem finite_ncard_inter_supportSet {μ : PlaneNorm} {D : Set Slope} {p : Plane}
    (hp : IsCorner μ p) (hsub : (D ∩ supportInterior μ p).Subsingleton) :
    (D ∩ supportSet μ p).Finite ∧ (D ∩ supportSet μ p).ncard ≤ 3 := by
  obtain ⟨a, b, ha, hb, hlt, -⟩ := exists_corner_support_extreme_endpoints hp
  have hne : a ≠ b := fun he => (ne_of_lt hlt) (congrArg (cornerSupportParam p) he)
  have hcover : D ∩ supportSet μ p ⊆ (D ∩ supportInterior μ p) ∪ {a, b} := by
    intro r hr
    by_cases hra : r = a
    · exact Or.inr (Or.inl hra)
    by_cases hrb : r = b
    · exact Or.inr (Or.inr hrb)
    exact Or.inl ⟨hr.1, supportInterior_of_ne_extreme_endpoints hp.1 ha hb hne hr.2 hra hrb⟩
  have hfin := hsub.finite.union ((finite_singleton b).insert a)
  refine ⟨hfin.subset hcover, ?_⟩
  calc
    (D ∩ supportSet μ p).ncard ≤ ((D ∩ supportInterior μ p) ∪ {a, b}).ncard :=
      ncard_le_ncard hcover hfin
    _ ≤ (D ∩ supportInterior μ p).ncard + ({a, b} : Set Slope).ncard := ncard_union_le _ _
    _ ≤ 3 := by
      have hi : (D ∩ supportInterior μ p).ncard ≤ 1 := by
        exact (ncard_le_one hsub.finite).mpr (fun a ha b hb => hsub ha hb)
      have he : ({a, b} : Set Slope).ncard ≤ 2 := (ncard_pair hne).le
      omega

end SmoothReductionAux

theorem Route.F134 (hF133 : Stmt.F133) : Stmt.F134 := by
  intro P _ hP μ hμ Q hQ
  have hfinite (p : Plane) (hp : IsCorner μ p) :=
    SmoothReductionAux.finite_ncard_inter_supportSet hp (hF133 P hP hμ hp)
  have hflat : (flatSlopes μ (slopeSet P)).Countable := by
    apply (Convex.countable_setOf_nontrivial_contactArc μ.2).mono
    intro r hr
    exact ⟨(slopeSet_subset_isCompact_symmetric P hP μ hμ).1 hr.1, hr.2⟩
  have hcorner : (cornerSlopes μ (slopeSet P)).Countable := by
    have hc := (SmoothReductionAux.countable_isCorner μ).biUnion
      (fun p hp => (hfinite p hp).1.countable)
    apply hc.mono
    rintro r ⟨hr, p, hp, hrp⟩
    exact mem_iUnion.mpr ⟨p, mem_iUnion.mpr ⟨hp, hr, hrp⟩⟩
  exact ⟨hfinite, hflat, hcorner, (hflat.union hcorner).union hQ.2.1⟩

end AhlbergHoffman.A2.PartF
