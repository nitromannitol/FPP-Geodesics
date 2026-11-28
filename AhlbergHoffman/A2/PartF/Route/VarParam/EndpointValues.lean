/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.VarParam
public import AhlbergHoffman.A2.PartF.Stmt.Omega5
public import AhlbergHoffman.A2.PartD.Route.Psi.CutOrder
public import AhlbergHoffman.R418.Rayb.Cocycle

/-!
# Endpoint values of the variation

Coalescence identifies the upper endpoint constraints;
at the lower endpoint all chain elements coalesce and their cocycles agree.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux

namespace VarParamAux

theorem chain_le {E : Ray} {N : ℕ} {f : Fin (N + 1) → Ray}
    (h : ∀ i : Fin N, PartD.EndsLE E (f i.castSucc) (f i.succ))
    {i j : Fin (N + 1)} (hij : i ≤ j) : PartD.EndsLE E (f i) (f j) := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hij
  have key : ∀ d, ∀ j : Fin (N + 1), j.val = i.val + d → PartD.EndsLE E (f i) (f j) := by
    intro d
    induction d with
    | zero =>
      intro j hj
      have he : j = i := Fin.ext (by omega)
      subst j
      exact Or.inl ⟨0, 0, fun _ => rfl⟩
    | succ d ih =>
      intro j hj
      have hb : i.val + d < N := by omega
      let k : Fin N := ⟨i.val + d, hb⟩
      have he : k.succ = j := Fin.ext (by dsimp [k]; omega)
      rw [← he]
      exact (ih k.castSucc rfl).trans (h k)
  exact key d j hd

theorem edgeVariation_eq_of_coalesce {C : Canon} {J : Chart} {O : OneSided}
    {ω : Config} {ρ : Slope} {g h : Ray} (hc : Coalesce g h) (e : EdgeIndex) :
    edgeVariation C J O ω ρ g e = edgeVariation C J O ω ρ h e := by
  unfold edgeVariation
  apply iSup_congr
  intro N
  apply iSup_congr
  intro f
  apply iSup_congr
  intro hf
  have he : cutLE C J ω 0 (f (Fin.last N)) g ↔ cutLE C J ω 0 (f (Fin.last N)) h :=
    PartD.endsLE_congr ⟨0, 0, fun _ => rfl⟩ ⟨0, 0, fun _ => rfl⟩ hc
  simp only [he]

theorem edgeVariation_eq_zero {C : Canon} {J : Chart} {O : OneSided}
    {ω : Config} {ρ : Slope} {g : Ray} (hc : Coalesce g (O.Gp ρ ω 0)) (e : EdgeIndex) :
    edgeVariation C J O ω ρ g e = 0 := by
  apply le_antisymm ?_ bot_le
  unfold edgeVariation
  refine iSup_le fun N => iSup_le fun f => iSup_le fun hf => iSup_le fun h => ?_
  have hcoal : ∀ i, Coalesce (f i) (O.Gp ρ ω 0) := by
    intro i
    have hlo : PartD.EndsLE (C.G J.rStar ω 0) (O.Gp ρ ω 0) (f i) :=
      h.1.trans (chain_le h.2.1 (Fin.zero_le i))
    have hhi : PartD.EndsLE (C.G J.rStar ω 0) (f i) (O.Gp ρ ω 0) :=
      ((chain_le h.2.1 (Fin.le_last i)).trans h.2.2).trans (Or.inl hc)
    exact PartD.coalesce_of_endsLE_of_endsLE hhi hlo
  have heq : ∀ i j, rayCocycle ω (f i) (hf i).1 = rayCocycle ω (f j) (hf j).1 := by
    intro i j
    exact R418.isBusemann_eq_of_coalesce (isBusemann_rayCocycle (hf i).1)
      (isBusemann_rayCocycle (hf j).1)
      (PartA.coalesce_trans (hcoal i) (PartA.coalesce_symmetric (hcoal j)))
  simp only [heq _ 0, sub_self, abs_zero, ENNReal.ofReal_zero, Finset.sum_const_zero]
  exact le_rfl

end VarParamAux

theorem Route.F704 (hF701 : Stmt.F701) : Stmt.F704 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO Ms Xint
  filter_upwards [hF701 P hP hμ hQ hC hJ hO Ms Xint] with ω hω
  intro ρ hρ y
  obtain ⟨hp, hm, _⟩ := hω ρ hρ
  constructor
  · unfold varValue
    simp only [VarParamAux.edgeVariation_eq_zero (hp y 0), mul_zero, tsum_zero]
  · unfold varValue varLength
    exact tsum_congr fun e => congrArg (fun v => ENNReal.ofReal (edgeCoeff e) * v)
      (VarParamAux.edgeVariation_eq_of_coalesce (hm y 0) e)

end AhlbergHoffman.A2.PartF
