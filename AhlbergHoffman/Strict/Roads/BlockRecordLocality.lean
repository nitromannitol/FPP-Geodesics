/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.Roads.BlockRecords
public import AhlbergHoffman.Strict.Roads.BlockMeasurable

/-! # Local measurability of the full patch-road record

Only the finitely many patch coordinates meeting the closed nominal
window are used. The sigma algebra on the underlying input space is arbitrary,
so the result applies directly to the tube-coordinate sigma algebra.
-/

@[expose] public noncomputable section

open MeasureTheory Set

namespace AhlbergHoffman.Strict.Roads

theorem roadRecord_scaledConcatenated_agree {z : ℤ × ℤ} (hz : z ≠ 0)
    {π π' : ℤ → grid.Walk 0 z} (m : ℕ+) {a b : ℝ} (hab : a ≤ b)
    (hπ : ∀ k ∈ Finset.Icc ⌊a * m⌋ ⌊b * m⌋, π k = π' k) :
    roadRecord (scaleClock (concatenatedWalk hz π) m) a b hab =
      roadRecord (scaleClock (concatenatedWalk hz π') m) a b hab := by
  let l := patchLengths hz π
  let l' := patchLengths hz π'
  let A : ℤ := ⌊a * m⌋
  let B : ℤ := ⌊b * m⌋
  let D := blockStart l A - blockStart l' A
  have hl : ∀ k ∈ Finset.Icc A B, l k = l' k := by
    intro k hk
    apply Subtype.ext
    exact congrArg SimpleGraph.Walk.length (hπ k hk)
  have hab' : A ≤ B := Int.floor_mono (mul_le_mul_of_nonneg_right hab (by positivity))
  have ha' : ⌊a * m⌋ ∈ Finset.Icc A B := Finset.mem_Icc.2 ⟨le_rfl, hab'⟩
  have hb' : ⌊b * m⌋ ∈ Finset.Icc A B := Finset.mem_Icc.2 ⟨hab', le_rfl⟩
  have hca := blockCut_agree_interval hl ha'
  have hcb := blockCut_agree_interval hl hb'
  have hleft : (blockStart l A : ℝ) ≤ blockCut l (a * m) := (blockCut_bounds l _).1
  have hright : blockCut l (b * m) ≤ blockStart l (B + 1) := (blockCut_bounds l _).2
  have hmid : blockCut l (a * m) ≤ blockCut l (b * m) := by
    simpa only [cutParameter_concatenatedWalk] using
      monotone_cutParameter (concatenatedWalk hz π) (mul_le_mul_of_nonneg_right hab (by positivity))
  have hcut (π₀ : ℤ → grid.Walk 0 z) (t : ℝ) :
      cutParameter (scaleClock (concatenatedWalk hz π₀) m) t = blockCut (patchLengths hz π₀) (t * m) := by
    rw [scaleClock_cutParameter, cutParameter_concatenatedWalk]
  apply roadRecord_agree_of_reindex
    (scaleClock_strictMono (blockClock_strictMono l) m)
    (scaleClock_strictMono (blockClock_strictMono l') m) hab D
  · simpa only [hcut] using hca
  · simpa only [hcut] using hcb
  · simp only [hcut]
    have hh := blockPoint_agree_interval hz hπ ⟨hleft, hmid.trans hright⟩
    change blockCut l (a * m) = blockCut l' (a * m) + (D : ℝ) at hca
    rw [show blockCut l (a * m) - (D : ℝ) = blockCut l' (a * m) by linarith only [hca]] at hh
    exact hh
  · simp only [hcut]
    have hh := blockPoint_agree_interval hz hπ ⟨hleft.trans hmid, hright⟩
    change blockCut l (b * m) = blockCut l' (b * m) + (D : ℝ) at hcb
    rw [show blockCut l (b * m) - (D : ℝ) = blockCut l' (b * m) by linarith only [hcb]] at hh
    exact hh
  · intro i hi0 hi1
    rw [hcut] at hi0 hi1
    have hi0' : blockStart l A ≤ i := (Int.le_floor.2 hleft).trans hi0
    have hi1' : i ≤ blockStart l (B + 1) := hi1.trans (Int.ceil_le.2 hright)
    exact blockVertex_agree_interval hz hπ ⟨hi0', hi1'⟩
  · intro u hu
    rw [hcut, hcut] at hu
    change blockClock l u / m = blockClock l' (u - D) / m
    rw [blockClock_agree_interval hl ⟨hleft.trans hu.1, hu.2.trans hright⟩]

local instance (z : ℤ × ℤ) : MeasurableSpace (grid.Walk 0 z) := ⊤
local instance (z : ℤ × ℤ) : Countable (grid.Walk 0 z) :=
  Function.Injective.countable (f := fun path : grid.Walk 0 z => path.support)
    SimpleGraph.Walk.support_injective

/-- The input sigma algebra may be the tube sigma algebra. -/
theorem measurable_roadRecord_scaledConcatenated {Ω : Type*} [MeasurableSpace Ω]
    {z : ℤ × ℤ} (hz : z ≠ 0) (π₀ : grid.Walk 0 z) {π : Ω → ℤ → grid.Walk 0 z}
    (m : ℕ+) {a b : ℝ} (hab : a ≤ b)
    (hπ : ∀ k ∈ Finset.Icc ⌊a * m⌋ ⌊b * m⌋, Measurable (fun ω => π ω k)) :
    Measurable[‹MeasurableSpace Ω›, borel _]
      (fun ω => roadRecord (scaleClock (concatenatedWalk hz (π ω)) m) a b hab) := by
  classical
  let K := Finset.Icc ⌊a * m⌋ ⌊b * m⌋
  let get (ω : Ω) : K → grid.Walk 0 z := fun k => π ω k
  let fill (v : K → grid.Walk 0 z) (k : ℤ) : grid.Walk 0 z :=
    if hk : k ∈ K then v ⟨k, hk⟩ else π₀
  have hm : Measurable get := Measurable.of_eval (fun k => hπ k k.property)
  have he : (fun ω => roadRecord (scaleClock (concatenatedWalk hz (π ω)) m) a b hab) =
      (fun v : K → grid.Walk 0 z => roadRecord (scaleClock (concatenatedWalk hz (fill v)) m) a b hab) ∘ get := by
    funext ω
    apply roadRecord_scaledConcatenated_agree hz m hab
    intro k hk
    dsimp only [fill, get]
    rw [dite_eq_left hk]
  rw [he]
  have hout : Measurable[inferInstance, borel _]
      (fun v : K → grid.Walk 0 z => roadRecord (scaleClock (concatenatedWalk hz (fill v)) m) a b hab) := by
    intro S _
    exact (Set.to_countable _).measurableSet
  exact hout.comp hm

end AhlbergHoffman.Strict.Roads
