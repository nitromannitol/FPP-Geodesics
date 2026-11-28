/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Output.ChainMeasurability
import Mathlib.Tactic
import Mathlib.MeasureTheory.Function.Floor

/-! # Measurability of the block clocks and of the output walk

The physical clock of a block is the affinely adjusted running
maximum of the horizontal coordinate; compare the `H7` clause `WorldRoadInputs.measurable_rule`.

* `pieceMaximum_interpolate`: the running maximum of a piecewise-linear interpolation from an
  integer is the maximum of its value at the end and its values at the integers in between;
* `measurable_blockClock_eval`, `measurable_chainClock_eval`: the block clocks and the glued
  clock of a chain with measurable vertices, block starts, block indices and levels are
  measurable at every point;
* `measurable_withClock`: the normalized clocked walk is measurable (the normalization origin is
  the ceiling of the first cut at level `0`).
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter SimpleGraph
open scoped Classical

namespace AhlbergHoffman.Strict.R415.Recipes.Output

open AhlbergHoffman.Strict.R415.Integrator Deterministic.Slots Deterministic.Replacement
  Recipes.Primary

/-! ### The running maximum of an interpolation -/

theorem interpolate_int (X : ℤ → ℝ) (q : ℤ) : Roads.interpolateSequence X q = X q := by
  simp [Roads.interpolateSequence]

theorem interpolate_le_max (X : ℤ → ℝ) (v : ℝ) :
    Roads.interpolateSequence X v ≤ max (X ⌊v⌋) (X (⌊v⌋ + 1)) := by
  unfold Roads.interpolateSequence
  have h0 : 0 ≤ v - ⌊v⌋ := sub_nonneg.mpr (Int.floor_le v)
  have h1 : 0 ≤ 1 - (v - ⌊v⌋) := by linarith [Int.lt_floor_add_one v]
  have m0 := mul_le_mul_of_nonneg_left (le_max_left (X ⌊v⌋) (X (⌊v⌋ + 1))) h1
  have m1 := mul_le_mul_of_nonneg_left (le_max_right (X ⌊v⌋) (X (⌊v⌋ + 1))) h0
  linarith

theorem interpolate_le_same (X : ℤ → ℝ) {v u : ℝ} (heq : ⌊v⌋ = ⌊u⌋) (hvu : v ≤ u) :
    Roads.interpolateSequence X v ≤ max (X ⌊u⌋) (Roads.interpolateSequence X u) := by
  unfold Roads.interpolateSequence
  rw [heq]
  have h0 : 0 ≤ v - ⌊u⌋ := by rw [← heq]; exact sub_nonneg.mpr (Int.floor_le v)
  have hvu' : v - ⌊u⌋ ≤ u - ⌊u⌋ := by linarith
  by_cases hX : X ⌊u⌋ ≤ X (⌊u⌋ + 1)
  · have := mul_le_mul_of_nonneg_right hvu' (sub_nonneg.mpr hX)
    exact le_max_of_le_right (by nlinarith)
  · have hX' : X (⌊u⌋ + 1) - X ⌊u⌋ ≤ 0 := by linarith
    have := mul_nonpos_of_nonneg_of_nonpos h0 hX'
    exact le_max_of_le_left (by nlinarith)

/-- The running maximum of a piecewise-linear interpolation from an integer `a` to `u ≥ a`. -/
theorem pieceMaximum_interpolate (X : ℤ → ℝ) (x : C(ℝ, ℝ))
    (hx : ∀ v, x v = Roads.interpolateSequence X v) {a : ℤ} {u : ℝ} (hau : (a : ℝ) ≤ u) :
    pieceMaximum x a u = max (x u) ((Finset.Icc a ⌊u⌋).sup'
      (Finset.nonempty_Icc.mpr (Int.le_floor.mpr hau)) X) := by
  rw [pieceMaximum_eq_sSup x hau]
  have hbdd : BddAbove (x '' Icc (a : ℝ) u) := (isCompact_Icc.image x.continuous).bddAbove
  have hne : (x '' Icc (a : ℝ) u).Nonempty := ⟨x u, u, ⟨hau, le_rfl⟩, rfl⟩
  apply le_antisymm
  · apply csSup_le hne
    rintro _ ⟨v, hv, rfl⟩
    rw [hx]
    have hav : a ≤ ⌊v⌋ := Int.le_floor.mpr hv.1
    have hvu : ⌊v⌋ ≤ ⌊u⌋ := Int.floor_mono hv.2
    by_cases hlt : ⌊v⌋ < ⌊u⌋
    · refine (interpolate_le_max X v).trans (le_max_of_le_right (max_le ?_ ?_))
      · exact Finset.le_sup' X (Finset.mem_Icc.mpr ⟨hav, hvu⟩)
      · exact Finset.le_sup' X (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    · have heq : ⌊v⌋ = ⌊u⌋ := le_antisymm hvu (not_lt.mp hlt)
      refine (interpolate_le_same X heq hv.2).trans (max_le ?_ ?_)
      · exact le_max_of_le_right (Finset.le_sup' X (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩))
      · exact le_max_of_le_left (by rw [hx])
  · apply max_le
    · exact le_csSup hbdd ⟨u, ⟨hau, le_rfl⟩, rfl⟩
    · apply Finset.sup'_le
      intro q hq
      have hq' := Finset.mem_Icc.mp hq
      rw [← interpolate_int X q, ← hx]
      exact le_csSup hbdd ⟨q, ⟨by exact_mod_cast hq'.1,
        (Int.cast_le.mpr hq'.2).trans (Int.floor_le u)⟩, rfl⟩

/-! ### Measurability of the clocks -/

section Clock

variable {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℤ → ℝ} {x : Ω → C(ℝ, ℝ)}

theorem measurable_interpolate_eval (hX : ∀ j, Measurable fun ω => X ω j) (v : ℝ) :
    Measurable fun ω => Roads.interpolateSequence (X ω) v := by
  unfold Roads.interpolateSequence
  exact (measurable_const.mul (hX _)).add (measurable_const.mul (hX _))

theorem measurable_pieceMaximum_interpolate (hX : ∀ j, Measurable fun ω => X ω j)
    (hx : ∀ ω v, x ω v = Roads.interpolateSequence (X ω) v) {a : ℤ} {u : ℝ}
    (hau : (a : ℝ) ≤ u) : Measurable fun ω => pieceMaximum (x ω) a u := by
  have he : (fun ω => pieceMaximum (x ω) a u) = fun ω => max (x ω u)
      ((Finset.Icc a ⌊u⌋).sup' (Finset.nonempty_Icc.mpr (Int.le_floor.mpr hau)) (X ω)) :=
    funext fun ω => pieceMaximum_interpolate (X ω) (x ω) (hx ω) hau
  rw [he]
  have hxu : Measurable fun ω => x ω u := by
    simp only [hx]
    exact measurable_interpolate_eval hX u
  have hsup : Measurable fun ω =>
      (Finset.Icc a ⌊u⌋).sup' (Finset.nonempty_Icc.mpr (Int.le_floor.mpr hau)) (X ω) := by
    have h := Finset.measurable_sup' (Finset.nonempty_Icc.mpr (Int.le_floor.mpr hau))
      (f := fun q ω => X ω q) fun q _ => hX q
    convert h using 1
    funext ω
    rw [Finset.sup'_apply]
  exact hxu.max hsup

theorem measurable_blockClock_eval (hX : ∀ j, Measurable fun ω => X ω j)
    (hx : ∀ ω v, x ω v = Roads.interpolateSequence (X ω) v) (a b t₀ t₁ : ℤ) {v : ℝ}
    (hav : (a : ℝ) ≤ v) (hab : a ≤ b) :
    Measurable fun ω => blockClock (x ω) a b t₀ t₁ v := by
  have hxw (w : ℝ) : Measurable fun ω => x ω w := by
    simp only [hx]
    exact measurable_interpolate_eval hX w
  have he : (fun ω => blockClock (x ω) a b t₀ t₁ v) = fun ω =>
      if x ω a < x ω b then adjustedClock (x ω) a b t₀ t₁ v else linearClock a b t₀ t₁ v := by
    funext ω
    unfold blockClock
    split_ifs <;> rfl
  rw [he]
  refine Measurable.ite (measurableSet_lt (hxw _) (hxw _)) ?_ measurable_const
  unfold adjustedClock
  have hpv := measurable_pieceMaximum_interpolate hX hx hav
  have hpb := measurable_pieceMaximum_interpolate hX hx (u := (b : ℝ)) (by exact_mod_cast hab)
  exact measurable_const.add (measurable_const.mul ((hpv.sub (hxw _)).div (hpb.sub (hxw _))))

variable {A : Ω → WalkChain} {P : Ω → SlotPartition}

/-- **The glued clock of a block-clocked chain is measurable at every point.** -/
theorem measurable_chainClock_eval (φ : ℤ × ℤ → ℝ)
    (hAv : ∀ q, Measurable fun ω => (A ω).vertex q)
    (hx : ∀ ω v, x ω v = Roads.interpolateSequence (fun j => φ ((A ω).vertex j)) v)
    (hAs : ∀ k, Measurable fun ω => Roads.blockStart (A ω).lengths k)
    (hAi : ∀ q, Measurable fun ω => Roads.blockIndex (A ω).lengths q)
    (hPb : ∀ k, Measurable fun ω => (P ω).boundary k)
    (hs : ∀ ω k, blockClock (x ω) ((A ω).starts k) ((A ω).starts (k + 1)) ((P ω).boundary k)
      ((P ω).boundary (k + 1)) ((A ω).starts k) = ((P ω).boundary k : ℝ))
    (he : ∀ ω k, blockClock (x ω) ((A ω).starts k) ((A ω).starts (k + 1)) ((P ω).boundary k)
      ((P ω).boundary (k + 1)) ((A ω).starts (k + 1)) = ((P ω).boundary (k + 1) : ℝ))
    (v : ℝ) :
    Measurable fun ω => (A ω).chainClock (P ω) (fun k => blockClock (x ω) ((A ω).starts k)
      ((A ω).starts (k + 1)) ((P ω).boundary k) ((P ω).boundary (k + 1))) (hs ω) (he ω) v := by
  have hX : ∀ j, Measurable fun ω => φ ((A ω).vertex j) := fun j =>
    measurable_select' (hAv j) (F := fun z (_ : Ω) => φ z) fun _ => measurable_const
  let Φ : ℤ × ℤ × ℤ × ℤ → Ω → ℝ := fun c ω =>
    if c.1 ≤ ⌊v⌋ ∧ ⌊v⌋ < c.2.1 then blockClock (x ω) c.1 c.2.1 c.2.2.1 c.2.2.2 v else 0
  have hΦ (c : ℤ × ℤ × ℤ × ℤ) : Measurable (Φ c) := by
    by_cases hc : c.1 ≤ ⌊v⌋ ∧ ⌊v⌋ < c.2.1
    · have he' : Φ c = fun ω => blockClock (x ω) c.1 c.2.1 c.2.2.1 c.2.2.2 v := by
        funext ω
        simp only [Φ, hc, and_self, ↓reduceIte]
      rw [he']
      exact measurable_blockClock_eval hX hx _ _ _ _
        ((Int.cast_le.mpr hc.1).trans (Int.floor_le v)) (by omega)
    · have he' : Φ c = fun _ => 0 := by
        funext ω
        simp only [Φ, hc, ↓reduceIte]
      rw [he']
      exact measurable_const
  have hk := hAi ⌊v⌋
  have hsel : Measurable fun ω =>
      (fun (k : ℤ) ω' => Φ (Roads.blockStart (A ω').lengths k,
        Roads.blockStart (A ω').lengths (k + 1), (P ω').boundary k, (P ω').boundary (k + 1)) ω')
        (Roads.blockIndex (A ω).lengths ⌊v⌋) ω :=
    measurable_select' hk fun k =>
      measurable_select' (((hAs k).prodMk ((hAs (k + 1)).prodMk ((hPb k).prodMk (hPb (k + 1))))))
        (F := Φ) hΦ
  convert hsel using 1
  funext ω
  obtain ⟨k, hk⟩ : ∃ k, k = Roads.blockIndex (A ω).lengths ⌊v⌋ := ⟨_, rfl⟩
  have h0 := Roads.blockStart_blockIndex_le (A ω).lengths ⌊v⌋
  have h1 := Roads.lt_blockStart_blockIndex_add_one (A ω).lengths ⌊v⌋
  rw [← hk] at h0 h1
  rw [← hk]
  have hv : v ∈ Icc ((A ω).starts k) ((A ω).starts (k + 1)) := by
    change v ∈ Icc (Roads.blockStart (A ω).lengths k : ℝ)
      (Roads.blockStart (A ω).lengths (k + 1) : ℝ)
    refine ⟨(Int.cast_le.mpr h0).trans (Int.floor_le v), ?_⟩
    have h2 : (⌊v⌋ : ℝ) + 1 ≤ Roads.blockStart (A ω).lengths (k + 1) := by exact_mod_cast h1
    linarith [Int.lt_floor_add_one v]
  rw [(A ω).chainClock_eq (P ω) _ (hs ω) (he ω) hv]
  change _ = if Roads.blockStart (A ω).lengths k ≤ ⌊v⌋ ∧
      ⌊v⌋ < Roads.blockStart (A ω).lengths (k + 1) then
    blockClock (x ω) (Roads.blockStart (A ω).lengths k) (Roads.blockStart (A ω).lengths (k + 1))
      ((P ω).boundary k) ((P ω).boundary (k + 1)) v else 0
  simp only [h0, h1, and_self, ↓reduceIte]
  rfl

/-- The first cut at level `0` of a measurable clock is measurable. -/
theorem measurable_normalizationCut (c : Ω → C(ℝ, ℝ)) (hc : ∀ u, Measurable fun ω => c ω u)
    (hm : ∀ ω, Monotone (c ω)) (hb : ∀ ω, Tendsto (c ω) atBot atBot)
    (ht : ∀ ω, Tendsto (c ω) atTop atTop) :
    Measurable fun ω => normalizationCut ((A ω).raw (c ω) (hm ω) (hb ω) (ht ω)) := by
  apply measurable_of_Iic
  intro u
  have hset : (fun ω => normalizationCut ((A ω).raw (c ω) (hm ω) (hb ω) (ht ω))) ⁻¹' Iic u =
      {ω | 0 ≤ c ω u} := by
    ext ω
    exact normalizationCut_le_iff _ u
  rw [hset]
  exact measurableSet_le measurable_const (hc u)

/-- The normalization origin of a measurable clock is measurable. -/
theorem measurable_origin (c : Ω → C(ℝ, ℝ)) (hc : ∀ u, Measurable fun ω => c ω u)
    (hm : ∀ ω, Monotone (c ω)) (hb : ∀ ω, Tendsto (c ω) atBot atBot)
    (ht : ∀ ω, Tendsto (c ω) atTop atTop) :
    Measurable fun ω => (A ω).origin (c ω) (hm ω) (hb ω) (ht ω) :=
  Int.measurable_ceil.comp (measurable_normalizationCut c hc hm hb ht)

/-- **The normalized clocked walk of a chain with measurable vertices and a measurable clock is
measurable.** -/
theorem measurable_withClock (hAv : ∀ q, Measurable fun ω => (A ω).vertex q)
    (c : Ω → C(ℝ, ℝ)) (hc : ∀ u, Measurable fun ω => c ω u) (hm : ∀ ω, Monotone (c ω))
    (hb : ∀ ω, Tendsto (c ω) atBot atBot) (ht : ∀ ω, Tendsto (c ω) atTop atTop) :
    Measurable fun ω => ((A ω).withClock (c ω) (hm ω) (hb ω) (ht ω)).1 := by
  have hN : Measurable fun ω => (A ω).origin (c ω) (hm ω) (hb ω) (ht ω) :=
    measurable_origin c hc hm hb ht
  have hvert : Measurable fun ω => ((A ω).withClock (c ω) (hm ω) (hb ω) (ht ω)).1.1 := by
    refine Measurable.of_eval fun j => ?_
    exact measurable_select' hN (F := fun n ω => (A ω).vertex (j + n)) fun n => hAv _
  have hclock : Measurable fun ω => ((A ω).withClock (c ω) (hm ω) (hb ω) (ht ω)).1.2 := by
    refine ContinuousMap.measurable_iff_eval.mpr fun u => ?_
    exact measurable_select' hN (F := fun n ω => c ω (u + n)) fun n => hc _
  exact hvert.prodMk hclock

theorem measurable_slotPartition_index (hPb : ∀ k, Measurable fun ω => (P ω).boundary k)
    (j : ℤ) : Measurable fun ω => (P ω).index j := by
  apply measurable_to_countable'
  intro k
  have hset : (fun ω => (P ω).index j) ⁻¹' {k} =
      {ω | (P ω).boundary k ≤ j} ∩ {ω | j < (P ω).boundary (k + 1)} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact SlotPartition.index_eq_iff _ j k
  rw [hset]
  exact (measurableSet_le (hPb k) measurable_const).inter
    (measurableSet_lt measurable_const (hPb (k + 1)))

/-- **The endpoint remainders of a measurable walk, partition, anchors, gauges and charges are
measurable** (the remainder-measurability input of H8). -/
theorem measurable_endpointRemainder (h : Plane →L[ℝ] ℝ) {env : Ω → Config}
    (he : Measurable env) {R : Ω → ParametrizedWalk} (hR : Measurable R)
    (hPb : ∀ k, Measurable fun ω => (P ω).boundary k) {K g Z : Ω → ℤ → ℝ}
    (hK : ∀ k, Measurable fun ω => K ω k) (hg : ∀ j, Measurable fun ω => g ω j)
    (hZ : ∀ j, Measurable fun ω => Z ω j) (β : ℝ) (i : ℤ) :
    Measurable fun ω => endpointRemainder h (env ω) (R ω) (P ω) (K ω) (g ω) (Z ω) β i := by
  unfold endpointRemainder cutBlock
  have hc : Measurable fun ω => (P ω).index (i - 1) := measurable_slotPartition_index hPb (i - 1)
  have hKc : Measurable fun ω => K ω ((P ω).index (i - 1)) :=
    measurable_select' hc (F := fun k ω => K ω k) hK
  have hb : Measurable fun ω => (P ω).boundary ((P ω).index (i - 1)) :=
    measurable_select' hc (F := fun k ω => (P ω).boundary k) hPb
  have hcut : Measurable fun ω => cutParameter (R ω) (i : ℝ) :=
    Primary.measurable_cutParameter_int hR (k := fun _ => i) measurable_const
  have hraw := Primary.measurable_rawOccurrenceCost h he hR hKc hcut
  have hgb : Measurable fun ω => g ω ((P ω).boundary ((P ω).index (i - 1))) :=
    measurable_select' hb (F := fun b ω => g ω b) hg
  have hsum : Measurable fun ω =>
      β * ∑ j ∈ Finset.Ico ((P ω).boundary ((P ω).index (i - 1))) i, Z ω j :=
    measurable_select' hb (F := fun b ω => β * ∑ j ∈ Finset.Ico b i, Z ω j) fun b =>
      measurable_const.mul (Finset.measurable_sum _ fun j _ => hZ j)
  exact (hraw.add hgb).sub hsum

end Clock

/-! ### The output on the world roads -/

variable {μ : PlaneNorm} {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {S : Schedule μ}

section Carrier

variable (I : Run P p S) (R : ℕ) (hR : 64 ≤ R) (Z : Fin 2 → ℤ → I.Ω → ℝ)
  (transition : Fin 2 → Fin 2 → ℤ → I.Ω → ℝ) (M : ℝ) (o : Fin 2)
  (hS : PiecesMeasurable fun ω => carrierPieces I transition o ω)
  (hF : ∀ j, Measurable fun ω => carrierFlag I Z M o ω j)
include hS hF

end Carrier

end AhlbergHoffman.Strict.R415.Recipes.Output
