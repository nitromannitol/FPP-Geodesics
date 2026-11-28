/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.RowLineAux.Velocity.RootPaths

/-! # Moving a marked root along the single line -/

@[expose] public section

open MeasureTheory Set Classical

namespace AhlbergHoffman.A2.PartC.RowVelocity

abbrev PalmData := LineState × ℤ × Bool

def anchor (ζ : ℤ × ℤ) (d : PalmData) : ℤ × ℤ := d.2.1 • ζ

noncomputable def path (ζ : ℤ × ℤ) (d : PalmData) : ℤ → ℤ × ℤ :=
  lineAt d.1 (anchor ζ d) d.2.2

def occupiedData (ζ : ℤ × ℤ) (H : Set LineState) : Set PalmData :=
  {d | d.1 ∈ H ∧ anchor ζ d ∈ occupied d.1}

theorem measurable_anchor (ζ : ℤ × ℤ) : Measurable (anchor ζ) :=
  (measurable_of_countable (fun a : ℤ => a • ζ)).comp measurable_snd.fst

theorem measurable_path (ζ : ℤ × ℤ) : Measurable (path ζ) :=
  measurable_lineAt.comp (measurable_fst.prodMk ((measurable_anchor ζ).prodMk measurable_snd.snd))

theorem measurableSet_occupiedData (ζ : ℤ × ℤ) {H : Set LineState} (hH : MeasurableSet H) :
    MeasurableSet (occupiedData ζ H) := by
  have hm : Measurable (fun p : LineState × (ℤ × ℤ) => p.1.2 p.2) :=
    measurable_from_prod_countable_left fun x => (measurable_pi_apply x).comp measurable_snd
  exact (hH.preimage measurable_fst).inter
    (measurableSet_eq_fun (hm.comp (measurable_fst.prodMk (measurable_anchor ζ))) measurable_const)

theorem single_of_occupiedData {ζ : ℤ × ℤ} {H : Set LineState} (hH : H ⊆ goodState)
    {d : PalmData} (hd : d ∈ occupiedData ζ H) : d.1 ∈ singleLineStates := by
  rcases hH hd.1 with hempty | hs
  · exact False.elim ((hempty ▸ hd.2 : anchor ζ d ∈ (∅ : Set (ℤ × ℤ))).elim)
  · exact hs

noncomputable def stepVector (ζ : ℤ × ℤ) (k : ℤ) (d : PalmData) : ℤ × ℤ :=
  path ζ d k - anchor ζ d

noncomputable def stepIndex (ζ : ℤ × ℤ) (k : ℤ) (d : PalmData) : ℤ :=
  parallelCoord ζ (stepVector ζ k d)

noncomputable def shiftedState (ξ ζ : ℤ × ℤ) (k : ℤ) (d : PalmData) : LineState :=
  stateShift (stepIndex ζ k d • rotZ ξ) d.1

noncomputable def shiftedMark (ξ ζ : ℤ × ℤ) (k : ℤ) (d : PalmData) : ℤ :=
  d.2.1 + dotZ ξ (stepVector ζ k d)

noncomputable def rawMove (ξ ζ : ℤ × ℤ) (k : ℤ) (d : PalmData) : PalmData :=
  (shiftedState ξ ζ k d, shiftedMark ξ ζ k d,
    directionFlag (shiftedState ξ ζ k d) (shiftedMark ξ ζ k d • ζ)
      (path ζ d (k + 1) - stepIndex ζ k d • rotZ ξ))

noncomputable def move (ξ ζ : ℤ × ℤ) (H : Set LineState) (k : ℤ) (d : PalmData) : PalmData :=
  if d ∈ occupiedData ζ H then rawMove ξ ζ k d else d

theorem measurable_stepVector (ζ : ℤ × ℤ) (k : ℤ) : Measurable (stepVector ζ k) :=
  ((measurable_pi_apply k).comp (measurable_path ζ)).sub (measurable_anchor ζ)

theorem measurable_stepIndex (ζ : ℤ × ℤ) (k : ℤ) : Measurable (stepIndex ζ k) :=
  (measurable_of_countable (parallelCoord ζ)).comp (measurable_stepVector ζ k)

theorem measurable_shiftedMark (ξ ζ : ℤ × ℤ) (k : ℤ) : Measurable (shiftedMark ξ ζ k) :=
  measurable_snd.fst.add ((measurable_of_countable (dotZ ξ)).comp (measurable_stepVector ζ k))

theorem measurable_shiftVector (ξ ζ : ℤ × ℤ) (k : ℤ) :
    Measurable (fun d : PalmData => stepIndex ζ k d • rotZ ξ) :=
  (measurable_of_countable (fun j : ℤ => j • rotZ ξ)).comp (measurable_stepIndex ζ k)

theorem measurable_shiftedState (ξ ζ : ℤ × ℤ) (k : ℤ) : Measurable (shiftedState ξ ζ k) := by
  exact measurable_stateShift_comp measurable_fst (measurable_shiftVector ξ ζ k)

theorem measurable_rawMove (ξ ζ : ℤ × ℤ) (k : ℤ) : Measurable (rawMove ξ ζ k) := by
  have hs := measurable_shiftedState ξ ζ k
  have hm := measurable_shiftedMark ξ ζ k
  have ha : Measurable (fun d : PalmData => shiftedMark ξ ζ k d • ζ) :=
    (measurable_of_countable (fun a : ℤ => a • ζ)).comp hm
  have hy : Measurable (fun d : PalmData => path ζ d (k + 1) - stepIndex ζ k d • rotZ ξ) :=
    ((measurable_pi_apply (k + 1)).comp (measurable_path ζ)).sub (measurable_shiftVector ξ ζ k)
  have hi : Measurable (fun d : PalmData =>
      (shiftedState ξ ζ k d, shiftedMark ξ ζ k d • ζ,
        path ζ d (k + 1) - stepIndex ζ k d • rotZ ξ)) := hs.prodMk (ha.prodMk hy)
  have hb := measurable_directionFlag.comp hi
  exact hs.prodMk (hm.prodMk hb)

theorem measurable_move (ξ ζ : ℤ × ℤ) {H : Set LineState} (hH : MeasurableSet H) (k : ℤ) :
    Measurable (move ξ ζ H k) :=
  Measurable.ite (measurableSet_occupiedData ζ hH) (measurable_rawMove ξ ζ k) measurable_id

theorem anchor_rawMove {ξ ζ : ℤ × ℤ} (hζ : dotZ ξ ζ = 1) (k : ℤ) (d : PalmData) :
    anchor ζ (rawMove ξ ζ k d) = path ζ d k - stepIndex ζ k d • rotZ ξ := by
  have hh := decompose hζ (stepVector ζ k d)
  change (d.2.1 + dotZ ξ (stepVector ζ k d)) • ζ = _
  rw [add_smul]
  change anchor ζ d + dotZ ξ (stepVector ζ k d) • ζ = _
  have hv : dotZ ξ (stepVector ζ k d) • ζ =
      stepVector ζ k d - stepIndex ζ k d • rotZ ξ := by
    exact eq_sub_iff_add_eq.2 hh.symm
  rw [hv]
  dsimp only [stepVector]
  abel

theorem rawMove_mem {ξ ζ : ℤ × ℤ} (hζ : dotZ ξ ζ = 1)
    {H : Set LineState} (hHg : H ⊆ goodState)
    (hHi : ∀ (j : ℤ) (s : LineState), stateShift (j • rotZ ξ) s ∈ H ↔ s ∈ H)
    {d : PalmData} (hd : d ∈ occupiedData ζ H) (k : ℤ) :
    rawMove ξ ζ k d ∈ occupiedData ζ H := by
  refine ⟨(hHi _ _).2 hd.1, ?_⟩
  rw [anchor_rawMove hζ]
  apply (occupied_stateShift _ _ _).2
  rw [sub_add_cancel]
  exact lineAt_mem (single_of_occupiedData hHg hd) _ _ _

theorem path_rawMove {ξ ζ : ℤ × ℤ} (hζ : dotZ ξ ζ = 1)
    {H : Set LineState} (hHg : H ⊆ goodState)
    (hHi : ∀ (j : ℤ) (s : LineState), stateShift (j • rotZ ξ) s ∈ H ↔ s ∈ H)
    {d : PalmData} (hd : d ∈ occupiedData ζ H) (k i : ℤ) :
    path ζ (rawMove ξ ζ k d) i = path ζ d (k + i) - stepIndex ζ k d • rotZ ξ := by
  have hs := single_of_occupiedData hHg hd
  have hs' := single_of_occupiedData hHg (rawMove_mem hζ hHg hHi hd k)
  let r : ℤ → ℤ × ℤ := fun j => path ζ d (k + j) - stepIndex ζ k d • rotZ ξ
  have hrg : IsBigeodesic (shiftedState ξ ζ k d).1 r :=
    line_translate (line_shift (lineAt_geodesic hs _ _) k) _
  have hr0 : r 0 = anchor ζ (rawMove ξ ζ k d) := by
    rw [anchor_rawMove hζ]
    simp only [r, add_zero]
  have hrange : range r ⊆ occupied (shiftedState ξ ζ k d) := by
    rintro x ⟨j, rfl⟩
    apply (occupied_stateShift _ _ _).2
    rw [sub_add_cancel]
    exact lineAt_mem hs _ _ _
  have he := lineAt_unique hs' (rawMove_mem hζ hHg hHi hd k).2 hrg hr0 hrange
  exact congrFun he.symm i

theorem rawMove_cancel {ξ ζ : ℤ × ℤ} (hζ : dotZ ξ ζ = 1)
    {H : Set LineState} (hHg : H ⊆ goodState)
    (hHi : ∀ (j : ℤ) (s : LineState), stateShift (j • rotZ ξ) s ∈ H ↔ s ∈ H)
    {d : PalmData} (hd : d ∈ occupiedData ζ H) (k : ℤ) :
    rawMove ξ ζ (-k) (rawMove ξ ζ k d) = d := by
  have hdk := rawMove_mem hζ hHg hHi hd k
  have hs := single_of_occupiedData hHg hd
  have hv : stepVector ζ (-k) (rawMove ξ ζ k d) = -stepVector ζ k d := by
    dsimp only [stepVector]
    rw [path_rawMove hζ hHg hHi hd, anchor_rawMove hζ, add_neg_cancel]
    rw [show path ζ d 0 = anchor ζ d from lineAt_zero hs hd.2 _]
    abel
  have hj : stepIndex ζ (-k) (rawMove ξ ζ k d) = -stepIndex ζ k d := by
    change parallelCoord ζ (stepVector ζ (-k) (rawMove ξ ζ k d)) = _
    rw [hv, parallelCoord_neg]
    rfl
  have hm : (rawMove ξ ζ (-k) (rawMove ξ ζ k d)).2.1 = d.2.1 := by
    change (rawMove ξ ζ k d).2.1 + dotZ ξ (stepVector ζ (-k) (rawMove ξ ζ k d)) = _
    rw [hv, dotZ_neg]
    change (d.2.1 + dotZ ξ (stepVector ζ k d)) + -dotZ ξ (stepVector ζ k d) = _
    abel
  have ht : (rawMove ξ ζ (-k) (rawMove ξ ζ k d)).1 = d.1 := by
    change stateShift (stepIndex ζ (-k) (rawMove ξ ζ k d) • rotZ ξ)
      (stateShift (stepIndex ζ k d • rotZ ξ) d.1) = _
    rw [hj, neg_smul, stateShift_add, neg_add_cancel, stateShift_zero]
  have hp : path ζ (rawMove ξ ζ (-k) (rawMove ξ ζ k d)) 1 = path ζ d 1 := by
    rw [path_rawMove hζ hHg hHi hdk, path_rawMove hζ hHg hHi hd, hj, neg_smul]
    rw [show k + (-k + 1) = 1 by omega]
    abel
  refine Prod.ext ht (Prod.ext hm ?_)
  change lineAt (rawMove ξ ζ (-k) (rawMove ξ ζ k d)).1
    ((rawMove ξ ζ (-k) (rawMove ξ ζ k d)).2.1 • ζ)
    (rawMove ξ ζ (-k) (rawMove ξ ζ k d)).2.2 1 = lineAt d.1 (d.2.1 • ζ) d.2.2 1 at hp
  rw [ht, hm] at hp
  have hb := congrArg (directionFlag d.1 (d.2.1 • ζ)) hp
  simpa only [directionFlag_lineAt hs] using hb

theorem move_cancel {ξ ζ : ℤ × ℤ} (hζ : dotZ ξ ζ = 1)
    {H : Set LineState} (hHg : H ⊆ goodState)
    (hHi : ∀ (j : ℤ) (s : LineState), stateShift (j • rotZ ξ) s ∈ H ↔ s ∈ H)
    (k : ℤ) (d : PalmData) : move ξ ζ H (-k) (move ξ ζ H k d) = d := by
  by_cases hd : d ∈ occupiedData ζ H
  · have hmd : move ξ ζ H k d = rawMove ξ ζ k d := ite_eq_left hd
    rw [hmd, move, ite_eq_left (rawMove_mem hζ hHg hHi hd k)]
    exact rawMove_cancel hζ hHg hHi hd k
  · have hmd : move ξ ζ H k d = d := ite_eq_right hd
    rw [hmd]
    exact ite_eq_right hd

noncomputable def successorEquiv {ξ ζ : ℤ × ℤ} (hζ : dotZ ξ ζ = 1)
    {H : Set LineState} (hHm : MeasurableSet H) (hHg : H ⊆ goodState)
    (hHi : ∀ (j : ℤ) (s : LineState), stateShift (j • rotZ ξ) s ∈ H ↔ s ∈ H) :
    PalmData ≃ᵐ PalmData where
  toFun := move ξ ζ H 1
  invFun := move ξ ζ H (-1)
  left_inv := move_cancel hζ hHg hHi 1
  right_inv d := by simpa only [neg_neg] using move_cancel hζ hHg hHi (-1) d
  measurable_toFun := measurable_move ξ ζ hHm 1
  measurable_invFun := measurable_move ξ ζ hHm (-1)

theorem move_mem_iff {ξ ζ : ℤ × ℤ} (hζ : dotZ ξ ζ = 1)
    {H : Set LineState} (hHg : H ⊆ goodState)
    (hHi : ∀ (j : ℤ) (s : LineState), stateShift (j • rotZ ξ) s ∈ H ↔ s ∈ H)
    (k : ℤ) (d : PalmData) : move ξ ζ H k d ∈ occupiedData ζ H ↔ d ∈ occupiedData ζ H := by
  by_cases hd : d ∈ occupiedData ζ H
  · rw [move, ite_eq_left hd]
    exact ⟨fun _ => hd, fun _ => rawMove_mem hζ hHg hHi hd k⟩
  · rw [move, ite_eq_right hd]

noncomputable def rootPath (ζ : ℤ × ℤ) (H : Set LineState) (d : PalmData) : ℤ → ℤ × ℤ :=
  if d ∈ occupiedData ζ H then fun i => path ζ d i - anchor ζ d else fun _ => 0

noncomputable def rootEnv (ζ : ℤ × ℤ) (d : PalmData) : Config :=
  R418.envAct (anchor ζ d) d.1.1

theorem measurable_rootPath (ζ : ℤ × ℤ) {H : Set LineState} (hH : MeasurableSet H) :
    Measurable (rootPath ζ H) := by
  refine Measurable.ite (measurableSet_occupiedData ζ hH) ?_ measurable_const
  exact Measurable.of_eval fun i => ((measurable_pi_apply i).comp (measurable_path ζ)).sub
    (measurable_anchor ζ)

theorem measurable_rootEnv (ζ : ℤ × ℤ) : Measurable (rootEnv ζ) := by
  exact measurable_envAct_comp measurable_fst.fst (measurable_anchor ζ)

theorem rootPath_zero {ζ : ℤ × ℤ} {H : Set LineState} (hHg : H ⊆ goodState) (d : PalmData) :
    rootPath ζ H d 0 = 0 := by
  by_cases hd : d ∈ occupiedData ζ H
  · rw [rootPath, ite_eq_left hd]
    change lineAt d.1 (anchor ζ d) d.2.2 0 - anchor ζ d = 0
    rw [lineAt_zero (single_of_occupiedData hHg hd) hd.2, sub_self]
  · rw [rootPath, ite_eq_right hd]

theorem rootPath_geodesic {ζ : ℤ × ℤ} {H : Set LineState} (hHg : H ⊆ goodState)
    {d : PalmData} (hd : d ∈ occupiedData ζ H) : IsBigeodesic (rootEnv ζ d) (rootPath ζ H d) := by
  rw [rootPath, ite_eq_left hd]
  exact line_translate (lineAt_geodesic (single_of_occupiedData hHg hd) _ _) _

theorem rootPath_move {ξ ζ : ℤ × ℤ} (hζ : dotZ ξ ζ = 1)
    {H : Set LineState} (hHg : H ⊆ goodState)
    (hHi : ∀ (j : ℤ) (s : LineState), stateShift (j • rotZ ξ) s ∈ H ↔ s ∈ H)
    (d : PalmData) : rootPath ζ H (move ξ ζ H 1 d) = rootedShift (rootPath ζ H d) 1 := by
  by_cases hd : d ∈ occupiedData ζ H
  · rw [move, ite_eq_left hd, rootPath, ite_eq_left (rawMove_mem hζ hHg hHi hd 1),
      rootPath, ite_eq_left hd]
    funext i
    rw [path_rawMove hζ hHg hHi hd, anchor_rawMove hζ]
    dsimp only [rootedShift]
    abel
  · rw [move, ite_eq_right hd, rootPath, ite_eq_right hd]
    rfl

theorem rootEnv_move {ξ ζ : ℤ × ℤ} (hζ : dotZ ξ ζ = 1)
    {H : Set LineState} (d : PalmData) :
    rootEnv ζ (move ξ ζ H 1 d) = R418.envAct (rootPath ζ H d 1) (rootEnv ζ d) := by
  by_cases hd : d ∈ occupiedData ζ H
  · rw [move, ite_eq_left hd, rootPath, ite_eq_left hd]
    change R418.envAct (anchor ζ (rawMove ξ ζ 1 d))
      (R418.envAct (stepIndex ζ 1 d • rotZ ξ) d.1.1) =
      R418.envAct (path ζ d 1 - anchor ζ d) (R418.envAct (anchor ζ d) d.1.1)
    rw [R418.envAct, R418.envAct, R418.envAct, R418.envAct, Shape.shift_shift, Shape.shift_shift,
      anchor_rawMove hζ]
    congr 1
    abel
  · rw [move, ite_eq_right hd, rootPath, ite_eq_right hd]
    exact (Shape.shift_zero _).symm

theorem mark_move (ξ ζ : ℤ × ℤ) (H : Set LineState) (d : PalmData) :
    (move ξ ζ H 1 d).2.1 - d.2.1 = dotZ ξ (rootPath ζ H d 1) := by
  by_cases hd : d ∈ occupiedData ζ H
  · rw [move, ite_eq_left hd, rootPath, ite_eq_left hd]
    change (d.2.1 + dotZ ξ (stepVector ζ 1 d)) - d.2.1 = _
    exact add_sub_cancel_left _ _
  · rw [move, ite_eq_right hd, rootPath, ite_eq_right hd, sub_self]
    simp only [dotZ, Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero]

end AhlbergHoffman.A2.PartC.RowVelocity
