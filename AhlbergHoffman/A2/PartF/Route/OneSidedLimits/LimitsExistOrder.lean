/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.OneSidedLimits.LimitsExistCalibration
public import AhlbergHoffman.A2.PartF.Route.OneSidedLimits.AccumBins
public import AhlbergHoffman.A2.PartD.Route.CutCylinder.Closed
public import AhlbergHoffman.A2.PartD.Route.Psi.CutOrder

/-!
# Compact ordered limits of rays

The closed rooted interval away from the reference ray is a compact linearly
ordered space with closed order intervals. Eventual monotonicity gives a unique
cluster point, hence convergence. This is the deterministic step in the existence of the one-sided ray limits.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace OneSidedLimitsAux

 theorem exists_limit_compact_eventually_ordered {α ι : Type*}
    [TopologicalSpace α] [CompactSpace α]
    (le : α → α → Prop) (hanti : ∀ a b, le a b → le b a → a = b)
    (hlo : ∀ a : α, IsClosed {b | le b a}) (hhi : ∀ a : α, IsClosed {b | le a b})
    {F : Filter ι} [F.NeBot] {f : ι → α} {V : Set ι} (hV : ∀ᶠ i in F, i ∈ V)
    (hdir : (∀ i ∈ V, ∀ᶠ j in F, le (f j) (f i)) ∨
      ∀ i ∈ V, ∀ᶠ j in F, le (f i) (f j)) : ∃ a, Tendsto f F (𝓝 a) := by
  obtain ⟨a, -, ha⟩ := (isCompact_univ : IsCompact (univ : Set α)).exists_mapClusterPt
    (f := F) (u := f) (by simp)
  refine ⟨a, isCompact_univ.tendsto_nhds_of_unique_mapClusterPt (by simp) ?_⟩
  intro b _ hb
  rcases hdir with hd | hd
  · have hbound (c : α) (hc : MapClusterPt c F f) (i : ι) (hi : i ∈ V) : le c (f i) :=
      (hlo (f i)).mem_of_mapClusterPt hc (hd i hi)
    exact hanti b a ((hhi b).mem_of_mapClusterPt ha (hV.mono fun i hi => hbound b hb i hi))
      ((hhi a).mem_of_mapClusterPt hb (hV.mono fun i hi => hbound a ha i hi))
  · have hbound (c : α) (hc : MapClusterPt c F f) (i : ι) (hi : i ∈ V) : le (f i) c :=
      (hhi (f i)).mem_of_mapClusterPt hc (hd i hi)
    exact hanti b a ((hlo a).mem_of_mapClusterPt hb (hV.mono fun i hi => hbound a ha i hi))
      ((hlo b).mem_of_mapClusterPt ha (hV.mono fun i hi => hbound b hb i hi))

 theorem exists_ray_limit_of_eventually_ordered {ι : Type*} {F : Filter ι} [F.NeBot]
    {ω : Config} (hω : IsMetricConfig ω) {x : Vertex} {E L U : Ray}
    (hE : E ∈ rays ω x) (hL : L ∈ rays ω x) (hU : U ∈ rays ω x)
    (hLU : PartD.EndsLE E L U) (hLE : L ≠ E)
    {f : ι → Ray} {V : Set ι} (hV : ∀ᶠ i in F, i ∈ V)
    (hf : ∀ i ∈ V, f i ∈ rays ω x ∧ PartD.EndsLE E L (f i) ∧ PartD.EndsLE E (f i) U)
    (hd : (∀ i ∈ V, ∀ᶠ j in F,
        PartB.GapSetAux.cutRayCode E (f j) ≤ PartB.GapSetAux.cutRayCode E (f i)) ∨
      ∀ i ∈ V, ∀ᶠ j in F,
        PartB.GapSetAux.cutRayCode E (f i) ≤ PartB.GapSetAux.cutRayCode E (f j)) :
    ∃ g : Ray, Tendsto f F (𝓝 g) := by
  classical
  let K : Set Ray := {g | g ∈ rays ω x ∧ PartD.EndsLE E L g ∧ PartD.EndsLE E g U}
  have hK : IsCompact K := (PartA.isCompact_rays ω x).of_isClosed_subset
    (PartD.isClosed_rootedInterval_proof hω hE hL hU hLU hLE) (fun _ h => h.1)
  have hself (g : Ray) : Coalesce g g := ⟨0, 0, fun _ => rfl⟩
  have hLK : L ∈ K := ⟨hL, Or.inl (hself L), hLU⟩
  have hnot (g : Ray) (hg : g ∈ K) : g ≠ E := by
    intro he
    exact PartD.cutCylinder_not_endsLE_cut hω hE hL hLE (he ▸ hg.2.1)
  have hinj : Function.Injective (fun g : K => PartB.GapSetAux.cutRayCode E g) := by
    intro g h he
    apply Subtype.ext
    by_contra hne
    exact PartD.cutCylinder_rayCode_ne hω g.2.1 h.2.1 hne
      (PartB.GapSetAux.cutRayCode_eq_iff.mp he)
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hcodes (g : Ray) (hg : g ∈ K) : Planar.rayCode E ≠ Planar.rayCode g :=
    PartD.cutCylinder_rayCode_ne hω hE hg.1 (hnot g hg).symm
  let leK (g h : K) := PartB.GapSetAux.cutRayCode E g ≤ PartB.GapSetAux.cutRayCode E h
  have hanti (g h : K) (hgh : leK g h) (hhg : leK h g) : g = h :=
    hinj (le_antisymm hgh hhg)
  have hlo (g : K) : IsClosed {h | leK h g} := by
    simpa only [Set.compl_ofPred, not_lt] using
      (PartB.GapSetAux.isOpen_cutRayCode_gt_fixed_in hcodes g.2).isClosed_compl
  have hhi (g : K) : IsClosed {h | leK g h} := by
    simpa only [Set.preimage_ofPred_eq, Set.compl_ofPred, not_lt] using
      ((PartB.GapSetAux.isOpen_cutRayCode_lt_fixed E g (hcodes g g.2)).preimage
        continuous_subtype_val).isClosed_compl
  let fK (i : ι) : K := if hi : i ∈ V then ⟨f i, hf i hi⟩ else ⟨L, hLK⟩
  have heq : ∀ᶠ i in F, (fK i : Ray) = f i := hV.mono fun i hi => by
    simp only [fK, dite_eq_left hi]
  have hdK : (∀ i ∈ V, ∀ᶠ j in F, leK (fK j) (fK i)) ∨
      ∀ i ∈ V, ∀ᶠ j in F, leK (fK i) (fK j) := by
    rcases hd with hd | hd
    · left
      intro i hi
      filter_upwards [hV, hd i hi] with j hj hji
      change PartB.GapSetAux.cutRayCode E (fK j) ≤ PartB.GapSetAux.cutRayCode E (fK i)
      simpa only [fK, dite_eq_left hi, dite_eq_left hj] using hji
    · right
      intro i hi
      filter_upwards [hV, hd i hi] with j hj hij
      change PartB.GapSetAux.cutRayCode E (fK i) ≤ PartB.GapSetAux.cutRayCode E (fK j)
      simpa only [fK, dite_eq_left hi, dite_eq_left hj] using hij
  obtain ⟨g, hg⟩ := exists_limit_compact_eventually_ordered leK hanti hlo hhi hV hdK
  exact ⟨g, ((continuous_subtype_val.tendsto g).comp hg).congr' heq⟩

end OneSidedLimitsAux
end AhlbergHoffman.A2.PartF
