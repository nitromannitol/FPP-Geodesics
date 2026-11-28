/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.CyclicOrderAux2Convex
public import AhlbergHoffman.A2.PartA.CyclicOrderAux2Selected
public import AhlbergHoffman.A2.PartA.CyclicOrderAux2Directions
public import Mathlib.Topology.Separation.Connected

/-!
# Cyclic end order when no two direction sets are the same singleton
-/

@[expose] public section

open Set

namespace AhlbergHoffman.A2.PartA

theorem exists_mem_contact_subset_avoiding {μ : PlaneNorm} {r s t : Plane →L[ℝ] ℝ}
    {K L M : Set Plane} (hK : IsConnected K)
    (hKr : K ⊆ contactArc μ r) (hLs : L ⊆ contactArc μ s) (hMt : M ⊆ contactArc μ t)
    (hrs : r ≠ s) (hrt : r ≠ t) :
    ∃ u ∈ K, K = {u} ∨ u ∉ L ∧ u ∉ M := by
  classical
  by_cases hsub : K.Subsingleton
  · obtain ⟨u, hu⟩ := hK.1
    exact ⟨u, hu, Or.inl (hsub.eq_singleton_of_mem hu)⟩
  · have hinf := hK.2.infinite_of_nontrivial (Set.not_subsingleton_iff.mp hsub)
    have hKL : (K ∩ L).Subsingleton :=
      fun _ hp _ hq => subsingleton_contactArc_inter hrs
        ⟨hKr hp.1, hLs hp.2⟩ ⟨hKr hq.1, hLs hq.2⟩
    have hKM : (K ∩ M).Subsingleton :=
      fun _ hp _ hq => subsingleton_contactArc_inter hrt
        ⟨hKr hp.1, hMt hp.2⟩ ⟨hKr hq.1, hMt hq.2⟩
    obtain ⟨u, hu, hunot⟩ := (hinf.sdiff (hKL.finite.union hKM.finite)).nonempty
    exact ⟨u, hu, Or.inr ⟨fun hp => hunot (Or.inl ⟨hu, hp⟩),
      fun hp => hunot (Or.inr ⟨hu, hp⟩)⟩⟩

theorem endsCCW_of_contact_direction_sets {μ : PlaneNorm} {r s t : Plane →L[ℝ] ℝ}
    (hr : IsSupporting μ r) (hs : IsSupporting μ s) (ht : IsSupporting μ t)
    {a b c : ℕ → ℤ × ℤ}
    (ha : Planar.IsRay Planar.squareLattice a) (hb : Planar.IsRay Planar.squareLattice b)
    (hc : Planar.IsRay Planar.squareLattice c)
    (hab : (range a ∩ range b).Finite) (hbc : (range b ∩ range c).Finite)
    (hac : (range a ∩ range c).Finite)
    (hda : dir a ⊆ contactArc μ r) (hdb : dir b ⊆ contactArc μ s)
    (hdc : dir c ⊆ contactArc μ t)
    (hsingle : ∀ u : Plane, ¬(dir a = {u} ∧ dir b = {u}) ∧
      ¬(dir b = {u} ∧ dir c = {u}) ∧ ¬(dir a = {u} ∧ dir c = {u}))
    (horder : SlopeCCW r s t) : EndsCCW a b c := by
  obtain ⟨hrs, hst, hrt⟩ := slopeCCW_pairwise_ne horder
  obtain ⟨_, _, hKa⟩ := dir_nonempty_isCompact_isConnected_of_planar_ray ha
  obtain ⟨_, _, hKb⟩ := dir_nonempty_isCompact_isConnected_of_planar_ray hb
  obtain ⟨_, _, hKc⟩ := dir_nonempty_isCompact_isConnected_of_planar_ray hc
  obtain ⟨u, hu, hcu⟩ := exists_mem_contact_subset_avoiding hKa hda hdb hdc hrs hrt
  obtain ⟨v, hv, hcv⟩ := exists_mem_contact_subset_avoiding hKb hdb hda hdc hrs.symm hst
  obtain ⟨w, hw, hcw⟩ := exists_mem_contact_subset_avoiding hKc hdc hda hdb hrt.symm hst.symm
  have hne : ∀ {K L : Set Plane} {p q : Plane}, p ∈ K → q ∈ L →
      (K = {p} ∨ p ∉ L) → (L = {q} ∨ q ∉ K) →
      (∀ z, ¬(K = {z} ∧ L = {z})) → p ≠ q := by
    intro K L p q hp hq hcp hcq hsingle he
    subst q
    rcases hcp with hKs | hpL
    · rcases hcq with hLs | hpK
      · exact hsingle p ⟨hKs, hLs⟩
      · exact hpK hp
    · exact hpL hq
  have huv : u ≠ v := hne hu hv (hcu.imp id And.left) (hcv.imp id And.left)
    (fun z => (hsingle z).1)
  have hvw : v ≠ w := hne hv hw (hcv.imp id And.right) (hcw.imp id And.right)
    (fun z => (hsingle z).2.1)
  have huw : u ≠ w := hne hu hw (hcu.imp id And.right) (hcw.imp id And.left)
    (fun z => (hsingle z).2.2)
  exact endsCCW_of_selected_directions_of_finite_intersections ha hb hc hab hbc hac
    hu hv hw hcu (hcv.imp id And.right)
    (argCCW_contacts_of_slopeCCW hr hs ht (hda hu) (hdb hv) (hdc hw) huv hvw huw horder)

end AhlbergHoffman.A2.PartA
