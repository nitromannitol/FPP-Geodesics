/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.VarParam.EndpointValuesCovariance
public import AhlbergHoffman.A2.PartF.Route.VarParamCovariance.VarParamE1NodeVariation
public import AhlbergHoffman.A2.PartB.CornerFlux.Variation.SelectedBusemann
public import AhlbergHoffman.A2.PartB.CornerFlux.Variation.CovComb

/-!
# Translation of the edgewise chain variation

Translation bijects finite chains, preserves the end
order, and translates their Busemann edge coordinates.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace VarParamCovarianceAux

theorem rayCocycle_translate_edge {ω : Config} {C : Canon} {J : Chart} {O : OneSided}
    {ρ : Slope} (z : Vertex) {g h : Ray} (hg : g ∈ varFamily C J O (latticeShift z ω) ρ)
    (hgz : h ∈ varFamily C J O ω ρ) (hpath : (fun n => g n + z) = h) (e : EdgeIndex) :
    edgeValue (rayCocycle (latticeShift z ω) g hg.1) e =
      edgeValue (rayCocycle ω h hgz.1) (edgeAdd z e) := by
  have hb : IsBusemann ω h (fun x y => rayCocycle (latticeShift z ω) g hg.1 (x - z) (y - z)) := by
    rw [← hpath]
    exact isBusemann_translate (isBusemann_rayCocycle hg.1)
  have heq := R418.isBusemann_unique (isBusemann_rayCocycle hgz.1) hb
  change rayCocycle (latticeShift z ω) g hg.1 e.1 (edgeHead e) = _
  rw [edgeValue, edgeHead_edgeAdd, heq]
  simp only [edgeAdd, add_sub_cancel_right]

/-- A bijection of the families preserving order, the lower endpoint and edge
coordinates preserves the corresponding edge variation. -/
theorem edgeVariation_eq_of_translate {C : Canon} {J : Chart} {O : OneSided}
    {ω : Config} {ρ : Slope} (z : Vertex)
    (hfamily : ∀ g, g ∈ varFamily C J O (latticeShift z ω) ρ ↔
      (fun n => g n + z) ∈ varFamily C J O ω ρ)
    (horder : ∀ g h, g ∈ varFamily C J O (latticeShift z ω) ρ →
      h ∈ varFamily C J O (latticeShift z ω) ρ →
      (cutLE C J (latticeShift z ω) 0 g h ↔
        cutLE C J ω 0 (fun n => g n + z) (fun n => h n + z)))
    (hlower : ∀ g, g ∈ varFamily C J O (latticeShift z ω) ρ →
      (cutLE C J (latticeShift z ω) 0 (O.Gp ρ (latticeShift z ω) 0) g ↔
        cutLE C J ω 0 (O.Gp ρ ω 0) (fun n => g n + z)))
    {g : Ray} (hg : g ∈ varFamily C J O (latticeShift z ω) ρ) (e : EdgeIndex) :
    edgeVariation C J O (latticeShift z ω) ρ g e =
      edgeVariation C J O ω ρ (fun n => g n + z) (edgeAdd z e) := by
  classical
  apply le_antisymm
  · unfold edgeVariation
    refine iSup_le fun N => iSup_le fun f => iSup_le fun hf => iSup_le fun hord => ?_
    let F (i : Fin (N + 1)) := fun n => f i n + z
    have hF (i) : F i ∈ varFamily C J O ω ρ := (hfamily _).mp (hf i)
    have ho : cutLE C J ω 0 (O.Gp ρ ω 0) (F 0) ∧
        (∀ i : Fin N, cutLE C J ω 0 (F i.castSucc) (F i.succ)) ∧
        cutLE C J ω 0 (F (Fin.last N)) (fun n => g n + z) :=
      ⟨(hlower _ (hf 0)).mp hord.1,
        fun i => (horder _ _ (hf _) (hf _)).mp (hord.2.1 i),
        (horder _ _ (hf _) hg).mp hord.2.2⟩
    refine le_iSup_of_le N (le_iSup_of_le F (le_iSup_of_le hF (le_iSup_of_le ho ?_)))
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro i _
    rw [rayCocycle_translate_edge z (hf i.succ) (hF i.succ) rfl,
      rayCocycle_translate_edge z (hf i.castSucc) (hF i.castSucc) rfl]
  · unfold edgeVariation
    refine iSup_le fun N => iSup_le fun F => iSup_le fun hF => iSup_le fun hord => ?_
    let f (i : Fin (N + 1)) := fun n => F i n - z
    have hinv (i : Fin (N + 1)) : (fun n => f i n + z) = F i := by
      funext n; exact sub_add_cancel _ _
    have hf (i) : f i ∈ varFamily C J O (latticeShift z ω) ρ :=
      (hfamily _).mpr (by rw [hinv]; exact hF i)
    have ho : cutLE C J (latticeShift z ω) 0 (O.Gp ρ (latticeShift z ω) 0) (f 0) ∧
        (∀ i : Fin N, cutLE C J (latticeShift z ω) 0 (f i.castSucc) (f i.succ)) ∧
        cutLE C J (latticeShift z ω) 0 (f (Fin.last N)) g := by
      refine ⟨(hlower _ (hf 0)).mpr ?_, fun i => (horder _ _ (hf _) (hf _)).mpr ?_,
        (horder _ _ (hf _) hg).mpr ?_⟩
      · rw [hinv]; exact hord.1
      · rw [hinv, hinv]; exact hord.2.1 i
      · rw [hinv]; exact hord.2.2
    refine le_iSup_of_le N (le_iSup_of_le f (le_iSup_of_le hf (le_iSup_of_le ho ?_)))
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro i _
    rw [rayCocycle_translate_edge z (hf i.succ) (hF i.succ) (hinv i.succ),
      rayCocycle_translate_edge z (hf i.castSucc) (hF i.castSucc) (hinv i.castSucc)]

end VarParamCovarianceAux
end AhlbergHoffman.A2.PartF
