/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.VarParam.Omega5Endpoints

/-!
# Appending jumps to variation chains

Deterministic estimates for the cocycle extension.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace VarParamAux

theorem snoc_chain_order {C : Canon} {J : Chart} {ω : Config} {N : ℕ}
    {f : Fin (N + 1) → Ray} {h : Ray}
    (hf : ∀ i : Fin N, cutLE C J ω 0 (f i.castSucc) (f i.succ))
    (hh : cutLE C J ω 0 (f (Fin.last N)) h) :
    ∀ i : Fin (N + 1), cutLE C J ω 0
      (Fin.snoc (α := fun _ => Ray) f h i.castSucc) (Fin.snoc (α := fun _ => Ray) f h i.succ) := by
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa only [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last] using hh
  · simpa only [Fin.snoc_castSucc, ← Fin.castSucc_succ] using hf j

theorem snoc_chain_sum {C : Canon} {J : Chart} {O : OneSided} {ω : Config} {ρ : Slope}
    {N : ℕ} (f : Fin (N + 1) → Ray) (hf : ∀ i, f i ∈ varFamily C J O ω ρ)
    (h : Ray) (hh : h ∈ varFamily C J O ω ρ)
    (hfs : ∀ i, Fin.snoc (α := fun _ => Ray) f h i ∈ varFamily C J O ω ρ) (e : EdgeIndex) :
    (∑ i : Fin (N + 1), ENNReal.ofReal
      |edgeValue (rayCocycle ω (Fin.snoc (α := fun _ => Ray) f h i.succ)
          (hfs i.succ).1) e -
        edgeValue (rayCocycle ω (Fin.snoc (α := fun _ => Ray) f h i.castSucc)
          (hfs i.castSucc).1) e|) =
    (∑ i : Fin N, ENNReal.ofReal
      |edgeValue (rayCocycle ω (f i.succ) (hf i.succ).1) e -
        edgeValue (rayCocycle ω (f i.castSucc) (hf i.castSucc).1) e|) +
      ENNReal.ofReal |edgeValue (rayCocycle ω h hh.1) e -
        edgeValue (rayCocycle ω (f (Fin.last N)) (hf (Fin.last N)).1) e| := by
  rw [Fin.sum_univ_castSucc]
  have hc (i : Fin (N + 1)) :
      rayCocycle ω (Fin.snoc (α := fun _ => Ray) f h i.castSucc) (hfs i.castSucc).1 =
        rayCocycle ω (f i) (hf i).1 := by
    congr 1
    exact Fin.snoc_castSucc (α := fun _ => Ray) h f i
  have hl : rayCocycle ω (Fin.snoc (α := fun _ => Ray) f h (Fin.last (N + 1)))
      (hfs (Fin.last (N + 1))).1 = rayCocycle ω h hh.1 := by
    congr 1
    exact Fin.snoc_last (α := fun _ => Ray) h f
  simp only [← Fin.castSucc_succ, Fin.succ_last, hc, hl]

theorem chain_sum_add_jump_le {C : Canon} {J : Chart} {O : OneSided} {ω : Config} {ρ : Slope}
    {N : ℕ} (f : Fin (N + 1) → Ray) (hf : ∀ i, f i ∈ varFamily C J O ω ρ)
    {h : Ray} (hh : h ∈ varFamily C J O ω ρ)
    (hlo : cutLE C J ω 0 (O.Gp ρ ω 0) (f 0))
    (hord : ∀ i : Fin N, cutLE C J ω 0 (f i.castSucc) (f i.succ))
    (hhi : cutLE C J ω 0 (f (Fin.last N)) h) (e : EdgeIndex) :
    (∑ i : Fin N, ENNReal.ofReal
      |edgeValue (rayCocycle ω (f i.succ) (hf i.succ).1) e -
        edgeValue (rayCocycle ω (f i.castSucc) (hf i.castSucc).1) e|) +
      ENNReal.ofReal |edgeValue (rayCocycle ω h hh.1) e -
        edgeValue (rayCocycle ω (f (Fin.last N)) (hf (Fin.last N)).1) e| ≤
      edgeVariation C J O ω ρ h e := by
  let F : Fin (N + 2) → Ray := Fin.snoc (α := fun _ => Ray) f h
  have hF : ∀ i, F i ∈ varFamily C J O ω ρ := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [F, Fin.snoc_last] using hh
    · simpa only [F, Fin.snoc_castSucc] using hf j
  rw [← snoc_chain_sum f hf h hh hF e]
  apply le_iSup_of_le (N + 1)
  apply le_iSup_of_le F
  apply le_iSup_of_le hF
  have ho : cutLE C J ω 0 (O.Gp ρ ω 0) (F 0) ∧
      (∀ i : Fin (N + 1), cutLE C J ω 0 (F i.castSucc) (F i.succ)) ∧
      cutLE C J ω 0 (F (Fin.last (N + 1))) h :=
    ⟨by simpa only [F, Fin.snoc_apply_zero] using hlo,
      snoc_chain_order hord hhi, by
        simp only [F, Fin.snoc_last]
        exact Or.inl ⟨0, 0, fun _ => rfl⟩⟩
  exact le_iSup_of_le ho le_rfl

theorem edgeVariation_add_jump_le {C : Canon} {J : Chart} {O : OneSided} {ω : Config} {ρ : Slope}
    {g h : Ray} (hg : g ∈ varFamily C J O ω ρ) (hh : h ∈ varFamily C J O ω ρ)
    (hlo : cutLE C J ω 0 (O.Gp ρ ω 0) g)
    (hgh : cutLE C J ω 0 g h) (e : EdgeIndex) :
    edgeVariation C J O ω ρ g e +
      ENNReal.ofReal |edgeValue (rayCocycle ω h hh.1) e - edgeValue (rayCocycle ω g hg.1) e| ≤
      edgeVariation C J O ω ρ h e := by
  have hjump : ENNReal.ofReal |edgeValue (rayCocycle ω h hh.1) e -
      edgeValue (rayCocycle ω g hg.1) e| ≤ edgeVariation C J O ω ρ h e := by
    have hb := chain_sum_add_jump_le (N := 0) (fun _ => g) (fun _ => hg) hh hlo
      (fun i => Fin.elim0 i) hgh e
    simpa only [Finset.univ_eq_empty, Finset.sum_empty, zero_add] using hb
  apply add_le_of_le_tsub_right_of_le hjump
  unfold edgeVariation
  refine iSup_le fun N => iSup_le fun f => iSup_le fun hf => iSup_le fun hord => ?_
  let F : Fin (N + 2) → Ray := Fin.snoc (α := fun _ => Ray) f g
  have hF : ∀ i, F i ∈ varFamily C J O ω ρ := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [F, Fin.snoc_last] using hg
    · simpa only [F, Fin.snoc_castSucc] using hf j
  have hb := chain_sum_add_jump_le F hF hh
    (by simpa only [F, Fin.snoc_apply_zero] using hord.1)
    (snoc_chain_order hord.2.1 hord.2.2)
    (by simpa only [F, Fin.snoc_last] using hgh) e
  rw [snoc_chain_sum f hf g hg hF e] at hb
  have hc : rayCocycle ω (F (Fin.last (N + 1))) (hF (Fin.last (N + 1))).1 =
      rayCocycle ω g hg.1 := by
    congr 1
    exact Fin.snoc_last (α := fun _ => Ray) g f
  rw [hc] at hb
  apply ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top
  apply le_trans ?_ hb
  apply add_le_add_left
  exact le_self_add

theorem varValue_add_jump_le {C : Canon} {J : Chart} {O : OneSided} {ω : Config} {ρ : Slope}
    {g h : Ray} (hg : g ∈ varFamily C J O ω ρ) (hh : h ∈ varFamily C J O ω ρ)
    (hlo : cutLE C J ω 0 (O.Gp ρ ω 0) g)
    (hgh : cutLE C J ω 0 g h) (e : EdgeIndex) :
    varValue C J O ω ρ g + ENNReal.ofReal (edgeCoeff e) *
      ENNReal.ofReal |edgeValue (rayCocycle ω h hh.1) e - edgeValue (rayCocycle ω g hg.1) e| ≤
      varValue C J O ω ρ h := by
  classical
  let d := ENNReal.ofReal (edgeCoeff e) * ENNReal.ofReal
    |edgeValue (rayCocycle ω h hh.1) e - edgeValue (rayCocycle ω g hg.1) e|
  have hb : ∀ i : EdgeIndex, ENNReal.ofReal (edgeCoeff i) * edgeVariation C J O ω ρ g i +
      (if i = e then d else 0) ≤ ENNReal.ofReal (edgeCoeff i) * edgeVariation C J O ω ρ h i := by
    intro i
    by_cases hi : i = e
    · subst i
      rw [ite_eq_left rfl]
      exact (mul_add _ _ _).symm.le.trans
        (mul_le_mul_right (edgeVariation_add_jump_le hg hh hlo hgh e) _)
    · rw [ite_eq_right hi, add_zero]
      exact mul_le_mul_right (edgeVariation_mono_upper hgh i) _
  have hs := ENNReal.tsum_le_tsum hb
  rw [ENNReal.tsum_add, tsum_ite_eq] at hs
  exact hs

theorem edge_sub_le_varValue_sub {C : Canon} {J : Chart} {O : OneSided} {ω : Config} {ρ : Slope}
    {g h : Ray} (hg : g ∈ varFamily C J O ω ρ) (hh : h ∈ varFamily C J O ω ρ)
    (hlo : cutLE C J ω 0 (O.Gp ρ ω 0) g)
    (hgh : cutLE C J ω 0 g h) (hfin : varValue C J O ω ρ h ≠ ⊤) (e : EdgeIndex) :
    edgeCoeff e * |edgeValue (rayCocycle ω h hh.1) e - edgeValue (rayCocycle ω g hg.1) e| ≤
      (varValue C J O ω ρ h).toReal - (varValue C J O ω ρ g).toReal := by
  have hgf : varValue C J O ω ρ g ≠ ⊤ := ne_top_of_le_ne_top hfin (varValue_mono_upper hgh)
  have hb := ENNReal.toReal_mono hfin (varValue_add_jump_le hg hh hlo hgh e)
  rw [ENNReal.toReal_add hgf (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (edgeCoeff_pos e).le,
    ENNReal.toReal_ofReal (abs_nonneg _)] at hb
  linarith only [hb]

theorem rayCocycle_eq_of_varValue_eq {C : Canon} {J : Chart} {O : OneSided} {ω : Config} {ρ : Slope}
    {g h : Ray} (hmet : IsMetricConfig ω)
    (hE : C.G J.rStar ω 0 ∈ rays ω (C.G J.rStar ω 0 0))
    (hg : g ∈ varFamily C J O ω ρ) (hh : h ∈ varFamily C J O ω ρ)
    (hlg : cutLE C J ω 0 (O.Gp ρ ω 0) g)
    (hlh : cutLE C J ω 0 (O.Gp ρ ω 0) h)
    (hfin : varValue C J O ω ρ h ≠ ⊤)
    (heq : varValue C J O ω ρ g = varValue C J O ω ρ h) :
    rayCocycle ω g hg.1 = rayCocycle ω h hh.1 := by
  have hadd (f : Ray) (hf : f ∈ rays ω (f 0)) : Additive (rayCocycle ω f hf) := by
    intro x y z
    dsimp [rayCocycle]
    ring
  apply (hadd g hg.1).ext_edgeValue (hadd h hh.1)
  intro e
  have key {a b : Ray} (ha : a ∈ varFamily C J O ω ρ) (hb : b ∈ varFamily C J O ω ρ)
      (hlo : cutLE C J ω 0 (O.Gp ρ ω 0) a) (hab : cutLE C J ω 0 a b)
      (hbfin : varValue C J O ω ρ b ≠ ⊤)
      (he : varValue C J O ω ρ a = varValue C J O ω ρ b) :
      edgeValue (rayCocycle ω a ha.1) e = edgeValue (rayCocycle ω b hb.1) e := by
    have h := edge_sub_le_varValue_sub ha hb hlo hab hbfin e
    rw [he, sub_self] at h
    have hz : |edgeValue (rayCocycle ω b hb.1) e - edgeValue (rayCocycle ω a ha.1) e| = 0 :=
      le_antisymm ((mul_le_mul_iff_of_pos_left (edgeCoeff_pos e)).mp (by simpa only [mul_zero] using h))
        (abs_nonneg _)
    exact (sub_eq_zero.mp (abs_eq_zero.mp hz)).symm
  rcases PartD.endsLE_or_endsLT hmet hE hg.1 hh.1 with hgh | hhg
  · exact key hg hh hlg hgh hfin heq
  · exact (key hh hg hlh hhg.endsLE (heq ▸ hfin) heq.symm).symm

theorem varFamily_end_bounds {C : Canon} {J : Chart} {O : OneSided} {ω : Config} {ρ : Slope}
    (hE : ∀ y, Coalesce (C.G J.rStar ω y) (C.G J.rStar ω 0))
    (hp : GloballyCoalescent (O.Gp ρ ω)) (hm : GloballyCoalescent (O.Gm ρ ω))
    (hpm : cutLE C J ω 0 (O.Gp ρ ω 0) (O.Gm ρ ω 0))
    {g : Ray} (hg : g ∈ varFamily C J O ω ρ) :
    cutLE C J ω 0 (O.Gp ρ ω 0) g ∧ cutLE C J ω 0 g (O.Gm ρ ω 0) := by
  rcases hg.2 with ⟨y, rfl | rfl⟩ | ⟨y, p, -, -, -, hext⟩
  · exact ⟨Or.inl (PartA.coalesce_symmetric (hp y 0)), PartD.EndsLE.trans (Or.inl (hp y 0)) hpm⟩
  · exact ⟨hpm.trans (Or.inl (PartA.coalesce_symmetric (hm y 0))), Or.inl (hm y 0)⟩
  · have hi : g ∈ endInterval C J O ω y ρ := by
      rcases hext with h | h
      · exact h.1.2
      · exact h.1.2
    exact ⟨(PartD.endsLE_congr (hE y) (hp y 0) ⟨0, 0, fun _ => rfl⟩).1 hi.2.1,
      (PartD.endsLE_congr (hE y) ⟨0, 0, fun _ => rfl⟩ (hm y 0)).1 hi.2.2⟩

end VarParamAux
end AhlbergHoffman.A2.PartF
