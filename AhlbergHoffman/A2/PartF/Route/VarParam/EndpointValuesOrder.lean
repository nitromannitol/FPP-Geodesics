/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.VarParam.EndpointValuesVariation
public import AhlbergHoffman.A2.PartF.Route.VarParam.EndpointValuesInterior
public import AhlbergHoffman.A2.PartB.GapSetAux.B10Order

/-!
# Rays modulo equality of ends in a cut order

The order quotient allows the usual variation inequalities to be applied
without requiring strictness of the finite chains in `edgeVariation`.
-/

@[expose] public section
open Set MeasureTheory
open scoped ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace VarParamAux

structure RayAtCut (ω : Config) (E : Ray) where
  path : Ray
  mem : path ∈ rays ω (path 0)

instance {ω : Config} {E : Ray} : Preorder (RayAtCut ω E) where
  le a b := PartD.EndsLE E a.path b.path
  le_refl _ := Or.inl ⟨0, 0, fun _ => rfl⟩
  le_trans _ _ _ := PartD.EndsLE.trans

instance {ω : Config} {E : Ray} [Fact (IsMetricConfig ω)]
    [Fact (E ∈ rays ω (E 0))] : Std.Total (α := RayAtCut ω E) (· ≤ ·) where
  total a b := by
    rcases PartD.endsLE_or_endsLT (Fact.out : IsMetricConfig ω) (Fact.out : E ∈ rays ω (E 0)) a.mem b.mem with h | h
    · exact Or.inl h
    · exact Or.inr h.endsLE

abbrev EndAtCut (ω : Config) (E : Ray) := Antisymmetrization (RayAtCut ω E) (· ≤ ·)

noncomputable instance {ω : Config} {E : Ray} [Fact (IsMetricConfig ω)]
    [Fact (E ∈ rays ω (E 0))] : LinearOrder (EndAtCut ω E) := by
  classical
  exact inferInstanceAs (LinearOrder (Antisymmetrization (RayAtCut ω E) (· ≤ ·)))

noncomputable def endCocycle {ω : Config} {E : Ray} (a : EndAtCut ω E) : Cocycle :=
  rayCocycle ω (ofAntisymmetrization (· ≤ ·) a).path (ofAntisymmetrization (· ≤ ·) a).mem

theorem endCocycle_mk {ω : Config} {E : Ray} (g : RayAtCut ω E) :
    endCocycle (toAntisymmetrization (· ≤ ·) g) = rayCocycle ω g.path g.mem := by
  have he := toAntisymmetrization_ofAntisymmetrization
    (a := toAntisymmetrization (· ≤ ·) g)
  have hr := (toAntisymmetrization_eq _ _ _).1 he
  exact R418.isBusemann_eq_of_coalesce (isBusemann_rayCocycle _)
    (isBusemann_rayCocycle _) (PartD.coalesce_of_endsLE_of_endsLE hr.1 hr.2)

theorem endsCCW_of_strict_cut_chain {E a b c : Ray} (hab : PartD.EndsLT E a b)
    (hbc : PartD.EndsLT E b c) : EndsCCW a b c := by
  rcases hab with ⟨ha, hbn⟩ | hab
  · rcases hbc with ⟨hb, _⟩ | hbc
    · exact (hbn hb).elim
    · exact PartD.flowOrd_first (PartA.coalesce_symmetric ha) hbc
  · rcases hbc with ⟨hb, _⟩ | hbc
    · exact (PartB.B10.not_coalesce_outer hab (PartA.coalesce_symmetric hb)).elim
    · exact PartB.B10.inner hab hbc

theorem endCocycle_variation_le {ω : Config} {E : Ray} [Fact (IsMetricConfig ω)]
    [Fact (E ∈ rays ω (E 0))] (x y : Vertex) :
    eVariationOn (fun a : EndAtCut ω E => endCocycle a x y) univ ≤
      ENNReal.ofReal (4 * (passageTime ω x y : ℝ)) := by
  classical
  let repr (a : EndAtCut ω E) := ofAntisymmetrization (· ≤ ·) a
  apply eVariationOn_le_of_finiteCyclicVariation
    (PartA.sum_abs_busemann_sub_le Fact.out)
    (g := fun a => (repr a).path) (fun a _ => (repr a).mem) ?_
    (fun a _ => isBusemann_rayCocycle (repr a).mem)
  intro a _ b _ c _ hab hbc
  have hstrict : ∀ d e : EndAtCut ω E, d < e → PartD.EndsLT E (repr d).path (repr e).path := by
    intro d e hde
    have hd : repr d < repr e := ofAntisymmetrization_lt_ofAntisymmetrization_iff.mpr hde
    apply endsLT_of_endsLE_of_not_coalesce hd.le
    intro hc
    exact hd.not_ge (Or.inl (PartA.coalesce_symmetric hc))
  exact endsCCW_of_strict_cut_chain (hstrict a b hab) (hstrict b c hbc)

theorem edgeVariation_le_interval {C : Canon} {J : Chart} {O : OneSided}
    {ω : Config} {ρ : Slope} [Fact (IsMetricConfig ω)]
    [Fact (C.G J.rStar ω 0 ∈ rays ω (C.G J.rStar ω 0 0))]
    (hp : O.Gp ρ ω 0 ∈ rays ω (O.Gp ρ ω 0 0))
    (hm : O.Gm ρ ω 0 ∈ rays ω (O.Gm ρ ω 0 0)) (e : EdgeIndex) :
    edgeVariation C J O ω ρ (O.Gm ρ ω 0) e ≤
      eVariationOn (fun a : EndAtCut ω (C.G J.rStar ω 0) => edgeValue (endCocycle a) e)
        (Icc (toAntisymmetrization (· ≤ ·) (RayAtCut.mk (E := C.G J.rStar ω 0) _ hp))
          (toAntisymmetrization (· ≤ ·) (RayAtCut.mk (E := C.G J.rStar ω 0) _ hm))) := by
  classical
  unfold edgeVariation
  refine iSup_le fun N => iSup_le fun f => iSup_le fun hf => iSup_le fun hord => ?_
  let F (i : Fin (N + 1)) : EndAtCut ω (C.G J.rStar ω 0) :=
    toAntisymmetrization (· ≤ ·) (RayAtCut.mk _ (hf i).1)
  let idx (i : ℕ) : Fin (N + 1) := ⟨min i N, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
  let seq (i : ℕ) := F (idx i)
  have hseq : Monotone seq := by
    intro i j hij
    exact chain_le hord.2.1 (show idx i ≤ idx j from min_le_min_right N hij)
  have hmem : ∀ i, seq i ∈ Icc
      (toAntisymmetrization (· ≤ ·) (RayAtCut.mk (E := C.G J.rStar ω 0) _ hp))
      (toAntisymmetrization (· ≤ ·) (RayAtCut.mk (E := C.G J.rStar ω 0) _ hm)) := by
    intro i
    exact ⟨hord.1.trans (chain_le hord.2.1 (Fin.zero_le (idx i))),
      (chain_le hord.2.1 (Fin.le_last (idx i))).trans hord.2.2⟩
  have hb := eVariationOn.sum_le (f := fun a : EndAtCut ω (C.G J.rStar ω 0) =>
    edgeValue (endCocycle a) e) (n := N) hseq hmem
  have hid (i : ℕ) (hi : i ≤ N) : idx i = ⟨i, Nat.lt_succ_of_le hi⟩ :=
    Fin.ext (Nat.min_eq_left hi)
  have heq : (∑ i : Fin N, ENNReal.ofReal
      |edgeValue (rayCocycle ω (f i.succ) (hf i.succ).1) e -
        edgeValue (rayCocycle ω (f i.castSucc) (hf i.castSucc).1) e|) =
      ∑ i ∈ Finset.range N, edist
        (edgeValue (endCocycle (seq (i + 1))) e) (edgeValue (endCocycle (seq i)) e) := by
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i _
    simp only [seq, hid (i + 1) (by omega), hid i (by omega), F,
      endCocycle_mk, edist_dist, Real.dist_eq]
    rfl
  rw [heq]
  exact hb

end VarParamAux
end AhlbergHoffman.A2.PartF
