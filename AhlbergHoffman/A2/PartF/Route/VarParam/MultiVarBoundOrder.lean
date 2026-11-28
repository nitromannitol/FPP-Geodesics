/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.VarParam.EndpointValuesSum

/-!
# Variation on the marked values and on ordered end intervals

Order helpers for the integral of the marked derivative profile. Strictly increasing
variation values give ordered ends. The end intervals for distinct labels are
disjoint, so their coordinate variations sum to the cyclic variation bound.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace VarParamAux

theorem marked_varValue_mono {C : Canon} {J : Chart} {O : OneSided} {ω : Config}
    {ρ : Slope} {g h : Ray} (hgh : cutLE C J ω 0 g h) :
    varValue C J O ω ρ g ≤ varValue C J O ω ρ h := by
  apply ENNReal.tsum_le_tsum
  intro e
  apply mul_le_mul_right
  unfold edgeVariation
  refine iSup_le fun N => iSup_le fun f => iSup_le fun hf => iSup_le fun hord => ?_
  exact le_iSup_of_le N (le_iSup_of_le f (le_iSup_of_le hf
    (le_iSup_of_le ⟨hord.1, hord.2.1, hord.2.2.trans hgh⟩ le_rfl)))

theorem marked_family_between {C : Canon} {J : Chart} {O : OneSided} {ω : Config}
    {ρ : Slope} (hE : ∀ y, Coalesce (C.G J.rStar ω y) (C.G J.rStar ω 0))
    (hp : GloballyCoalescent (O.Gp ρ ω)) (hm : GloballyCoalescent (O.Gm ρ ω))
    (hpm : cutLE C J ω 0 (O.Gp ρ ω 0) (O.Gm ρ ω 0))
    {g : Ray} (hg : g ∈ varFamily C J O ω ρ) :
    cutLE C J ω 0 (O.Gp ρ ω 0) g ∧ cutLE C J ω 0 g (O.Gm ρ ω 0) := by
  rcases hg.2 with ⟨y, rfl | rfl⟩ | ⟨y, p, _, _, _, hext⟩
  · exact ⟨Or.inl (hp 0 y), PartD.EndsLE.trans (Or.inl (hp y 0)) hpm⟩
  · exact ⟨hpm.trans (Or.inl (hm 0 y)), Or.inl (hm y 0)⟩
  · have hmem : g ∈ endInterval C J O ω y ρ := by
      rcases hext with h | h
      · exact h.1.2
      · exact h.1.2
    exact ⟨(PartD.endsLE_congr (hE y) (hp y 0) ⟨0, 0, fun _ => rfl⟩).1 hmem.2.1,
      (PartD.endsLE_congr (hE y) ⟨0, 0, fun _ => rfl⟩ (hm y 0)).1 hmem.2.2⟩

theorem marked_nodes_bounds {C : Canon} {J : Chart} {O : OneSided} {ω : Config}
    {ρ : Slope} {L : ℝ} (hL : 0 ≤ L) (hlen : ENNReal.ofReal L = varLength C J O ω ρ)
    (hp : O.Gp ρ ω 0 ∈ rays ω (O.Gp ρ ω 0 0))
    (hm : O.Gm ρ ω 0 ∈ rays ω (O.Gm ρ ω 0 0))
    (hbetween : ∀ g ∈ varFamily C J O ω ρ,
      cutLE C J ω 0 (O.Gp ρ ω 0) g ∧ cutLE C J ω 0 g (O.Gm ρ ω 0)) :
    varNodes C J O ω ρ ⊆ Icc 0 L ∧ 0 ∈ varNodes C J O ω ρ ∧ L ∈ varNodes C J O ω ρ := by
  have hsub : varValues C J O ω ρ ⊆ Icc 0 L := by
    rintro t ⟨ht, g, hg, hv⟩
    refine ⟨ht, ?_⟩
    have hh := marked_varValue_mono (O := O) (ρ := ρ) (hbetween g hg).2
    change varValue C J O ω ρ g ≤ varLength C J O ω ρ at hh
    rw [hv, ← hlen] at hh
    exact (ENNReal.ofReal_le_ofReal_iff hL).mp hh
  have hzero : varValue C J O ω ρ (O.Gp ρ ω 0) = 0 := by
    unfold varValue
    simp only [edgeVariation_eq_zero (g := O.Gp ρ ω 0) ⟨0, 0, fun _ => rfl⟩,
      mul_zero, tsum_zero]
  refine ⟨closure_minimal hsub isClosed_Icc, subset_closure ?_, subset_closure ?_⟩
  · exact ⟨le_rfl, O.Gp ρ ω 0, ⟨hp, Or.inl ⟨0, Or.inl rfl⟩⟩,
      hzero.trans ENNReal.ofReal_zero.symm⟩
  · exact ⟨hL, O.Gm ρ ω 0, ⟨hm, Or.inl ⟨0, Or.inr rfl⟩⟩, hlen.symm⟩

theorem marked_values_variation_le {C : Canon} {J : Chart} {O : OneSided} {ω : Config}
    {ρ : Slope} [Fact (IsMetricConfig ω)]
    [Fact (C.G J.rStar ω 0 ∈ rays ω (C.G J.rStar ω 0 0))]
    {L : ℝ} {B : ℝ → Cocycle}
    (hp : O.Gp ρ ω 0 ∈ rays ω (O.Gp ρ ω 0 0))
    (hm : O.Gm ρ ω 0 ∈ rays ω (O.Gm ρ ω 0 0))
    (hbetween : ∀ g ∈ varFamily C J O ω ρ,
      cutLE C J ω 0 (O.Gp ρ ω 0) g ∧ cutLE C J ω 0 g (O.Gm ρ ω 0))
    (hsub : varValues C J O ω ρ ⊆ Icc 0 L)
    (hat : ∀ g (hg : g ∈ varFamily C J O ω ρ) t, t ∈ Icc 0 L →
      varValue C J O ω ρ g = ENNReal.ofReal t → B t = rayCocycle ω g hg.1)
    (x y : Vertex) :
    eVariationOn (fun t => B t x y) (varValues C J O ω ρ) ≤
      eVariationOn (fun a : EndAtCut ω (C.G J.rStar ω 0) => endCocycle a x y)
        (Icc (toAntisymmetrization (· ≤ ·) (RayAtCut.mk _ hp))
          (toAntisymmetrization (· ≤ ·) (RayAtCut.mk _ hm))) := by
  classical
  rw [eVariationOn.eVariationOn_eq_strictMonoOn]
  apply iSup_le
  rintro ⟨n, u, hum, hus⟩
  have hex (i : Fin (n + 1)) := (hus i (Nat.le_of_lt_succ i.isLt)).2
  choose g hg hv using hex
  let F (i : Fin (n + 1)) : EndAtCut ω (C.G J.rStar ω 0) :=
    toAntisymmetrization (· ≤ ·) (RayAtCut.mk _ (hg i).1)
  have hmono : Monotone F := by
    intro i j hij
    rcases hij.eq_or_lt with he | hij
    · exact he ▸ le_rfl
    · by_contra hn
      have hji : F j ≤ F i := (le_of_not_ge hn)
      have hvle := marked_varValue_mono (C := C) (J := J) (O := O) (ρ := ρ) hji
      rw [hv i, hv j] at hvle
      have hlt := hum (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt) hij
      exact (not_le_of_gt hlt) ((ENNReal.ofReal_le_ofReal_iff
        (hus i (Nat.le_of_lt_succ i.isLt)).1).mp hvle)
  have hmem (i : Fin (n + 1)) : F i ∈ Icc
      (toAntisymmetrization (· ≤ ·) (RayAtCut.mk (E := C.G J.rStar ω 0) _ hp))
      (toAntisymmetrization (· ≤ ·) (RayAtCut.mk (E := C.G J.rStar ω 0) _ hm)) :=
    hbetween _ (hg i)
  have hb := sum_fin_le_eVariationOn (F := fun a : EndAtCut ω (C.G J.rStar ω 0) =>
    endCocycle a x y) hmono hmem
  have heq (i : Fin (n + 1)) : endCocycle (F i) x y = B (u i) x y := by
    dsimp only [F]
    rw [endCocycle_mk, ← hat _ (hg i) (u i) (hsub (hus i (Nat.le_of_lt_succ i.isLt))) (hv i)]
  simp only [heq] at hb
  simpa only [← Fin.sum_univ_eq_sum_range, Fin.val_succ, Fin.val_castSucc] using hb

theorem marked_sum_interval_variation_le {C : Canon} {J : Chart} {O : OneSided} {ω : Config}
    [Fact (IsMetricConfig ω)] [Fact (C.G J.rStar ω 0 ∈ rays ω (C.G J.rStar ω 0 0))]
    (S : Set Slope)
    (hext : ∀ ρ ∈ S, O.Gp ρ ω 0 ∈ labelRays ω 0 ρ ∧ O.Gm ρ ω 0 ∈ labelRays ω 0 ρ ∧
      cutLE C J ω 0 (O.Gp ρ ω 0) (O.Gm ρ ω 0))
    (hinterval : ∀ ρ ∈ S, labelRays ω 0 ρ = endInterval C J O ω 0 ρ) (x y : Vertex) :
    ∑' ρ : S, eVariationOn
      (fun a : EndAtCut ω (C.G J.rStar ω 0) => endCocycle a x y)
      (Icc (toAntisymmetrization (· ≤ ·) (RayAtCut.mk _ (rays_self (hext ρ ρ.2).1.1)))
        (toAntisymmetrization (· ≤ ·) (RayAtCut.mk _ (rays_self (hext ρ ρ.2).2.1.1)))) ≤
      ENNReal.ofReal (4 * (passageTime ω x y : ℝ)) := by
  classical
  let l (ρ : S) : EndAtCut ω (C.G J.rStar ω 0) :=
    toAntisymmetrization (· ≤ ·) (RayAtCut.mk _ (rays_self (hext ρ ρ.2).1.1))
  let u (ρ : S) : EndAtCut ω (C.G J.rStar ω 0) :=
    toAntisymmetrization (· ≤ ·) (RayAtCut.mk _ (rays_self (hext ρ ρ.2).2.1.1))
  have hlu : ∀ ρ, l ρ ≤ u ρ := fun ρ => (hext ρ ρ.2).2.2
  have hsep : ∀ a b, a ≠ b → u a < l b ∨ u b < l a := by
    intro a b hne
    by_cases hab : u a < l b
    · exact Or.inl hab
    right
    by_contra hba
    have hblau : l b ≤ u a := le_of_not_gt hab
    have halbu : l a ≤ u b := le_of_not_gt hba
    rcases le_total (l a) (l b) with hll | hll
    · have hmem : O.Gp b ω 0 ∈ labelRays ω 0 a := by
        rw [hinterval a a.2]
        exact ⟨(hext b b.2).1.1, hll, hblau⟩
      exact hne (Subtype.ext (PartA.busemannLinearTo_unique hmem.2 (hext b b.2).1.2))
    · have hmem : O.Gp a ω 0 ∈ labelRays ω 0 b := by
        rw [hinterval b b.2]
        exact ⟨(hext a a.2).1.1, hll, halbu⟩
      exact hne (Subtype.ext (PartA.busemannLinearTo_unique (hext a a.2).1.2 hmem.2))
  exact (tsum_variation_le (fun a : EndAtCut ω (C.G J.rStar ω 0) => endCocycle a x y)
    l u hlu hsep).trans (endCocycle_variation_le x y)

end VarParamAux
end AhlbergHoffman.A2.PartF
