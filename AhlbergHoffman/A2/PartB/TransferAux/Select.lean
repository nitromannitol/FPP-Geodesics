/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong and Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.TransferAux.Select.Stage
public import AhlbergHoffman.Infra.RayGlue

/-! # A measurable extremal ray in a cylinder -/

@[expose] public section

open MeasureTheory Set
open AhlbergHoffman.Planar

namespace AhlbergHoffman.A2.PartB.Transfer

theorem exists_measurable_cylinder_extremum (reverse : Bool)
    (v : ℤ × ℤ) (p : ℕ → ℤ × ℤ) (m : ℕ) :
    ∃ a : Config → ℕ → ℤ × ℤ, Measurable a ∧
      ∀ ω : Config, IsMetricConfig ω →
        (∃ h ∈ rays ω v, AgreeUpTo h p m) →
        a ω ∈ rays ω v ∧ AgreeUpTo (a ω) p m ∧
          ∀ b ∈ rays ω v, AgreeUpTo b p m →
            if reverse then rayCode b ≤ rayCode (a ω)
            else rayCode (a ω) ≤ rayCode b := by
  classical
  refine ⟨cylinderSelection reverse v p m, ?_, ?_⟩
  · apply measurable_pi_iff.2
    intro i
    by_cases hi : i ≤ m
    · simp [cylinderSelection, hi]
    · simp only [cylinderSelection, ite_eq_right hi]
      exact (measurable_pi_apply i).comp (measurable_prefixStage reverse v p m (i - m))
  · intro ω hω hseed
    have ha : cylinderSelection reverse v p m ω ∈ rays ω v :=
      cylinderSelection_mem_rays reverse hω hseed
    have hagree : AgreeUpTo (cylinderSelection reverse v p m ω) p m := by
      intro i hi
      simp [cylinderSelection, hi]
    refine ⟨ha, hagree, ?_⟩
    intro b hb hbp
    by_cases hab : cylinderSelection reverse v p m ω = b
    · subst b
      simp
    · let a := cylinderSelection reverse v p m ω
      have hroot : a 0 = b 0 := (ha.1).trans hb.1.symm
      have habPrefix : AgreeUpTo a b m := by
        intro i hi
        exact (hagree i hi).trans (hbp i hi).symm
      obtain ⟨hkagree, hksplit⟩ := Planar.splitIndex_spec hroot hab
      have hmk : m ≤ Planar.splitIndex a b := by
        by_contra h
        have hlt : Planar.splitIndex a b < m := by omega
        exact hksplit (habPrefix (Planar.splitIndex a b + 1) (by omega))
      let k := Planar.splitIndex a b
      have hkagree' : ∀ i ≤ k, a i = b i := by
        simpa [k] using hkagree
      have hksplit' : a (k + 1) ≠ b (k + 1) := by
        simpa [k] using hksplit
      have hplanarA := Glue.isRay_planar hω.1 ha.2
      have hplanarB := Glue.isRay_planar hω.1 hb.2
      have hdigitsNe := Planar.turnDigit_ne_of hplanarA.adj hplanarB.adj hkagree' hksplit'
      let r := k - m
      have hmr : m + r = k := Nat.add_sub_of_le hmk
      have hstageB : ∀ i ≤ k, prefixStage reverse v p m r ω i = b i := by
        intro i hi
        have hi' : i ≤ m + r := by rw [hmr]; exact hi
        have hsel := cylinderSelection_eq_stage_prefix reverse v p m r ω hi'
        calc
          prefixStage reverse v p m r ω i = a i := (hsel).symm
          _ = b i := hkagree' i hi
      let P : Fin 4 → Prop := fun d =>
        HasRayPrefix v (k + 1) (codeChild (prefixStage reverse v p m r ω) k d) ω
      let db := turnDigit b k
      have hP : P db := by
        change HasRayPrefix v (k + 1) (codeChild (prefixStage reverse v p m r ω) k db) ω
        refine ⟨b, hb, ?_⟩
        intro i hi
        symm
        exact codeChild_eq_of_turnDigit hstageB rfl hplanarB.adj i hi
      let ds := chooseCode reverse P
      have hselStage : ∀ i ≤ k + 1,
          a i = codeChild (prefixStage reverse v p m r ω) k ds i := by
        intro i hi
        have hmrs : m + (r + 1) = k + 1 := by
          calc
            m + (r + 1) = (m + r) + 1 := by omega
            _ = k + 1 := congrArg Nat.succ hmr
        have hi' : i ≤ m + (r + 1) := by rw [hmrs]; exact hi
        have hout := cylinderSelection_eq_stage_prefix reverse v p m (r + 1) ω hi'
        have hstage : prefixStage reverse v p m (r + 1) ω =
            codeChild (prefixStage reverse v p m r ω) k ds := by
          funext j
          simp [prefixStage, stageNext, hmr, P, ds]
        calc
          a i = prefixStage reverse v p m (r + 1) ω i := hout
          _ = codeChild (prefixStage reverse v p m r ω) k ds i := congrFun hstage i
      have haDigit : turnDigit a k = ds := by
        calc
          turnDigit a k = turnDigit (codeChild (prefixStage reverse v p m r ω) k ds) k := by
            apply Planar.turnDigit_congr
            · exact hselStage k (by omega)
            · exact hselStage (k + 1) le_rfl
            · exact hselStage (k - 1) (by omega)
          _ = ds := turnDigit_codeChild _ _ _
      by_cases hr : reverse
      · have hle : db ≤ turnDigit a k := by
          rw [haDigit]
          simpa [ds, hr] using chooseCode_max P ⟨db, hP⟩ hP
        have hlt : turnDigit b k < turnDigit a k := lt_of_le_of_ne hle (Ne.symm hdigitsNe)
        have hray : rayCode b < rayCode a :=
          (Planar.rayCode_lt_iff_of_split
            (fun j hj => (Planar.turnDigit_eq_of_agree hkagree' hj).symm)
            hdigitsNe.symm).2 hlt
        simpa [a, hr] using le_of_lt hray
      · have hle : turnDigit a k ≤ db := by
          rw [haDigit]
          simpa [ds, hr] using chooseCode_min P ⟨db, hP⟩ hP
        have hlt : turnDigit a k < turnDigit b k := lt_of_le_of_ne hle hdigitsNe
        have hray : rayCode a < rayCode b :=
          (Planar.rayCode_lt_iff_of_split
            (fun j hj => Planar.turnDigit_eq_of_agree hkagree' hj) hdigitsNe).2 hlt
        simpa [a, hr] using le_of_lt hray

end AhlbergHoffman.A2.PartB.Transfer
