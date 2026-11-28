/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.CyclicOrderAux2Extension
public import AhlbergHoffman.A2.PartA.CyclicOrderAux2Neighborhoods
public import AhlbergHoffman.A2.PartA.CommonDirAux

/-!
# Reading cyclic order from selected limiting directions
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace AhlbergHoffman.A2.PartA

open Planar R418

theorem endsCCW_of_selected_directions {a b c : ℕ → ℤ × ℤ}
    (ha : Planar.IsRay squareLattice a) (hb : Planar.IsRay squareLattice b)
    (hc : Planar.IsRay squareLattice c)
    (hba0 : b 0 = a 0) (hca0 : c 0 = a 0)
    (hab : TreeLike a b) (hbc : TreeLike b c) (hac : TreeLike a c)
    (hneab : a ≠ b) (hnebc : b ≠ c) (hneac : a ≠ c)
    {u v w : Plane} (hu : u ∈ dir a) (hv : v ∈ dir b) (hw : w ∈ dir c)
    (hchoice₁ : dir a = {u} ∨ u ∉ dir b ∧ u ∉ dir c)
    (hchoice₂ : dir b = {v} ∨ v ∉ dir c)
    (horder : ArgCCW (planeToComplex u) (planeToComplex v) (planeToComplex w)) :
    EndsCCW a b c := by
  obtain ⟨U, V, W, hUc, hVc, hWc, hU, hV, hW, ho⟩ :=
    exists_closed_neighborhoods_argCCW horder
  have huU : u ∈ U := mem_of_mem_nhds hU
  have hvV : v ∈ V := mem_of_mem_nhds hV
  have hwW : w ∈ W := mem_of_mem_nhds hW
  have hvU : v ∉ U := fun hvU => (argCCW_pairwise_ne (ho v hvU v hvV w hwW)).1 rfl
  have hwU : w ∉ U := fun hwU => (argCCW_pairwise_ne (ho w hwU v hvV w hwW)).2.2 rfl
  have hwV : w ∉ V := fun hwV => (argCCW_pairwise_ne (ho u huU w hwV w hwW)).2.1 rfl
  let M := splitIndex a b + splitIndex b c + splitIndex c a + 1
  have hMab : splitIndex a b < M := by dsimp only [M]; omega
  have hMbc : splitIndex b c < M := by dsimp only [M]; omega
  have hMca : splitIndex c a < M := by dsimp only [M]; omega
  obtain ⟨f, hf, hfpre, hfU, hfloc⟩ :=
    exists_prefix_extension_of_singleton_or_avoids ha ![b, c] hu (by
      rcases hchoice₁ with hsingle | hother
      · exact Or.inl hsingle
      · right; intro j; fin_cases j
        · exact hother.1
        · exact hother.2) hU M
  have hfdir : dir f ⊆ U := fun p hp => hUc.mem_of_mapClusterPt hp.2 hfU
  have hfb : TreeLike f b := treeLike_of_prefix_or_avoid hab (fun i =>
    (hfloc i).imp id (fun h j => h 0 j))
  have hfc : TreeLike f c := treeLike_of_prefix_or_avoid hac (fun i =>
    (hfloc i).imp id (fun h j => h 1 j))
  obtain ⟨g, hg, hgpre, hgV, hgloc⟩ :=
    exists_prefix_extension_of_singleton_or_avoids hb ![f, c] hv (by
      rcases hchoice₂ with hsingle | hother
      · exact Or.inl hsingle
      · right; intro j; fin_cases j
        · exact fun hp => hvU (hfdir hp)
        · exact hother) hV M
  have hgdir : dir g ⊆ V := fun p hp => hVc.mem_of_mapClusterPt hp.2 hgV
  have hgf : TreeLike g f := treeLike_of_prefix_or_avoid (treeLike_symm hfb) (fun i =>
    (hgloc i).imp id (fun h j => h 0 j))
  have hgc : TreeLike g c := treeLike_of_prefix_or_avoid hbc (fun i =>
    (hgloc i).imp id (fun h j => h 1 j))
  obtain ⟨h, hh, hhpre, hhW, hhloc⟩ :=
    exists_prefix_extension_avoiding hc ![f, g] hw (by
      intro j; fin_cases j
      · exact fun hp => hwU (hfdir hp)
      · exact fun hp => hwV (hgdir hp)) hW M
  have hhf : TreeLike h f := treeLike_of_prefix_or_avoid (treeLike_symm hfc) (fun i =>
    (hhloc i).imp id (fun h j => h 0 j))
  have hhg : TreeLike h g := treeLike_of_prefix_or_avoid (treeLike_symm hgc) (fun i =>
    (hhloc i).imp id (fun h j => h 1 j))
  have hf0 : f 0 = a 0 := hfpre 0 (Nat.zero_le M)
  have hg0 : g 0 = f 0 := (hgpre 0 (Nat.zero_le M)).trans (hba0.trans hf0.symm)
  have hh0 : h 0 = f 0 := (hhpre 0 (Nat.zero_le M)).trans (hca0.trans hf0.symm)
  have hneq : ∀ {a b f g : ℕ → ℤ × ℤ}, a 0 = b 0 → a ≠ b → splitIndex a b < M →
      (∀ i ≤ M, f i = a i) → (∀ i ≤ M, g i = b i) → f ≠ g := by
    intro a b f g h0 hne hM hf hg he
    have hp := (splitIndex_spec h0 hne).2
    apply hp
    rw [← hf _ hM, ← hg _ hM, he]
  have hfg : f ≠ g := hneq hba0.symm hneab hMab hfpre hgpre
  have hgh : g ≠ h := hneq (hba0.trans hca0.symm) hnebc hMbc hgpre hhpre
  have hhf' : h ≠ f := hneq hca0 hneac.symm hMca hhpre hfpre
  have hfo : EndsCCW f g h := by
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hfU
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp hgV
    obtain ⟨N₃, hN₃⟩ := eventually_atTop.mp hhW
    obtain ⟨N₄, hN₄⟩ := eventually_atTop.mp
      (hf.tendsto_cofinite.eventually (eventually_cofinite_ne 0))
    obtain ⟨N₅, hN₅⟩ := eventually_atTop.mp
      (hg.tendsto_cofinite.eventually (eventually_cofinite_ne 0))
    obtain ⟨N₆, hN₆⟩ := eventually_atTop.mp
      (hh.tendsto_cofinite.eventually (eventually_cofinite_ne 0))
    apply endsCCW_of_eventually_argCCW hf.injective hg.injective hh.injective
    refine ⟨N₁ + N₂ + N₃ + N₄ + N₅ + N₆, fun i j k hi hj hk => ?_⟩
    have hp := ho _ (hN₁ i (by omega)) _ (hN₂ j (by omega)) _ (hN₃ k (by omega))
    have hn₁ : 0 < ‖toPlane (f i)‖ := norm_pos_iff.mpr (Shape.toPlane_ne_zero (hN₄ i (by omega)))
    have hn₂ : 0 < ‖toPlane (g j)‖ := norm_pos_iff.mpr (Shape.toPlane_ne_zero (hN₅ j (by omega)))
    have hn₃ : 0 < ‖toPlane (h k)‖ := norm_pos_iff.mpr (Shape.toPlane_ne_zero (hN₆ k (by omega)))
    simp only [unitDir, planeToComplex_smul] at hp
    exact (argCCW_pos_smul_iff (inv_pos.mpr hn₁) (inv_pos.mpr hn₂) (inv_pos.mpr hn₃)).mp hp
  have htree : TreeSBtw f g h := (endsCCW_iff_treeSBtw hf hg hh hg0 hh0
    (treeLike_symm hgf) (treeLike_symm hhg) (treeLike_symm hhf) hhf'.symm hfg hgh).mp hfo
  have htree' : TreeSBtw a b c := (treeSBtw_iff_of_prefix ha.adj hb.adj hc.adj
    hba0.symm (hba0.trans hca0.symm) hneab hnebc hneac.symm
    hMab hMbc hMca hfpre hgpre hhpre).mp htree
  exact (endsCCW_iff_treeSBtw ha hb hc hba0 hca0 hab hbc hac hneac hneab hnebc).mpr htree'

theorem endsCCW_of_selected_directions_of_finite_intersections {a b c : ℕ → ℤ × ℤ}
    (ha : Planar.IsRay squareLattice a) (hb : Planar.IsRay squareLattice b)
    (hc : Planar.IsRay squareLattice c)
    (hab : (range a ∩ range b).Finite) (hbc : (range b ∩ range c).Finite)
    (hac : (range a ∩ range c).Finite)
    {u v w : Plane} (hu : u ∈ dir a) (hv : v ∈ dir b) (hw : w ∈ dir c)
    (hchoice₁ : dir a = {u} ∨ u ∉ dir b ∧ u ∉ dir c)
    (hchoice₂ : dir b = {v} ∨ v ∉ dir c)
    (horder : ArgCCW (planeToComplex u) (planeToComplex v) (planeToComplex w)) :
    EndsCCW a b c := by
  obtain ⟨B, hB⟩ := exists_box_bound_of_finite ((hab.union hbc).union hac)
  let N := B + (max |(a 0).1| |(a 0).2|).toNat +
    (max |(b 0).1| |(b 0).2|).toNat + (max |(c 0).1| |(c 0).2|).toNat + 1
  have hN : 0 < N := by dsimp only [N]; omega
  have hBN : B ≤ N := by dsimp only [N]; omega
  have hroot (g : ℕ → ℤ × ℤ) (hroot : (max |(g 0).1| |(g 0).2|).toNat ≤ N) :
      max |(g 0).1| |(g 0).2| ≤ (N : ℤ) := by
    have := Int.self_le_toNat (max |(g 0).1| |(g 0).2|)
    omega
  obtain ⟨i, hi⟩ := exists_isLastVisit_of_injective ha.injective (hroot a (by dsimp only [N]; omega))
  obtain ⟨j, hj⟩ := exists_isLastVisit_of_injective hb.injective (hroot b (by dsimp only [N]; omega))
  obtain ⟨k, hk⟩ := exists_isLastVisit_of_injective hc.injective (hroot c (by dsimp only [N]; omega))
  have hab' := disjoint_tails_of_box_containing_intersection (l := j) ha
    (fun z hz => hB z (Or.inl (Or.inl hz))) hBN hi
  have hbc' := disjoint_tails_of_box_containing_intersection (l := k) hb
    (fun z hz => hB z (Or.inl (Or.inr hz))) hBN hj
  have hac' := disjoint_tails_of_box_containing_intersection (l := k) ha
    (fun z hz => hB z (Or.inr hz)) hBN hi
  obtain ⟨f, g, h, hf, hg, hh, hg0, hh0, hfg, hgh, hfh,
    hnefg, hnegh, hnefh, hfa, hgb, hhc, _⟩ :=
    exists_rooted_tree_of_lastVisits ha hb hc hN hi hj hk hab' hbc' hac'
  have hdf := dir_eq_of_coalesce hfa
  have hdg := dir_eq_of_coalesce hgb
  have hdh := dir_eq_of_coalesce hhc
  have hfo := endsCCW_of_selected_directions hf hg hh hg0 hh0 hfg hgh hfh
    hnefg hnegh hnefh (hdf.symm ▸ hu) (hdg.symm ▸ hv) (hdh.symm ▸ hw)
    (by simpa only [hdf, hdg, hdh] using hchoice₁)
    (by simpa only [hdg, hdh] using hchoice₂) horder
  exact endsCCW_of_coalesce hf hg hh ha hb hc hfa hgb hhc hfo

end AhlbergHoffman.A2.PartA
