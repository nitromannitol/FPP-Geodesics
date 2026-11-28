/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.CornerFlux.Marked.Defs
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Measurability of the marked shift
-/

@[expose] public section

open MeasureTheory

namespace AhlbergHoffman.A2.PartB.CornerFlux.Marked

theorem measurable_tsum_nonneg {α ι : Type*} [MeasurableSpace α] [Countable ι]
    {f : ι → α → ℝ} (hf : ∀ i, Measurable (f i)) (h0 : ∀ i a, 0 ≤ f i a) :
    Measurable (fun a => ∑' i, f i a) := by
  have h1 : Measurable (fun a => ∑' i, ENNReal.ofReal (f i a)) :=
    Measurable.tsum fun i => (hf i).ennreal_ofReal
  have h2 := h1.ennreal_toReal
  convert h2 using 2 with a
  rw [ENNReal.tsum_toReal_eq (fun i => ENNReal.ofReal_ne_top)]
  exact tsum_congr fun i => (ENNReal.toReal_ofReal (h0 i a)).symm

theorem measurable_setIntegral_Ioc {α : Type*} [MeasurableSpace α] {G : α × ℝ → ℝ}
    (hG : Measurable G) {lo hi : α → ℝ} (hlo : Measurable lo) (hhi : Measurable hi) :
    Measurable (fun a => ∫ x in Set.Ioc (lo a) (hi a), G (a, x)) := by
  have h : ∀ a, (∫ x in Set.Ioc (lo a) (hi a), G (a, x)) =
      ∫ x, (Set.Ioc (lo a) (hi a)).indicator (fun x => G (a, x)) x := fun a =>
    (integral_indicator measurableSet_Ioc).symm
  simp_rw [h]
  have hs : MeasurableSet {q : α × ℝ | q.2 ∈ Set.Ioc (lo q.1) (hi q.1)} :=
    (measurableSet_lt (hlo.comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd (hhi.comp measurable_fst))
  have hm : Measurable (fun q : α × ℝ =>
      (Set.Ioc (lo q.1) (hi q.1)).indicator (fun x => G (q.1, x)) q.2) := by
    have : (fun q : α × ℝ => (Set.Ioc (lo q.1) (hi q.1)).indicator (fun x => G (q.1, x)) q.2) =
        {q : α × ℝ | q.2 ∈ Set.Ioc (lo q.1) (hi q.1)}.indicator G := by
      ext q
      simp only [Set.indicator, Set.mem_ofPred_eq]
      split_ifs <;> rfl
    rw [this]
    exact hG.indicator hs
  exact (hm.stronglyMeasurable.integral_prod_right (ν := volume)).measurable

variable {B : Config → ℝ → Cocycle}

theorem measurable_deriv_edge
    (hd : ∀ x y, Measurable (fun p : Config × ℝ => deriv (fun r => B p.1 r x y) p.2))
    (e : EdgeIndex) :
    Measurable (fun p : Config × ℝ => deriv (fun r => edgeValue (B p.1 r) e) p.2) :=
  hd e.1 (edgeHead e)

theorem measurable_mShift
    (hd : ∀ x y, Measurable (fun p : Config × ℝ => deriv (fun r => B p.1 r x y) p.2))
    (z : Vertex) : Measurable (fun p : Config × ℝ => mShift B p.1 z p.2) := by
  unfold mShift
  exact measurable_tsum_nonneg
    (fun e => (continuous_abs.measurable.comp (measurable_deriv_edge hd e)).const_mul _)
    (fun e a => mul_nonneg (edgeCoeff_pos _).le (abs_nonneg _))

theorem measurable_profile
    (hd : ∀ x y, Measurable (fun p : Config × ℝ => deriv (fun r => B p.1 r x y) p.2))
    (z : Vertex) : Measurable (fun p : Config × ℝ => Profile B p.1 p.2 z) :=
  hd 0 z

theorem measurable_rParam
    (hd : ∀ x y, Measurable (fun p : Config × ℝ => deriv (fun r => B p.1 r x y) p.2))
    (L : Config → ℝ) (z : Vertex) :
    Measurable (fun p : Config × ℝ => rParam L B p.1 z p.2) := by
  have hM := measurable_mShift hd z
  have hG : Measurable (fun q : (Config × ℝ) × ℝ => mShift B q.1.1 z q.2) :=
    hM.comp (measurable_fst.comp measurable_fst |>.prodMk measurable_snd)
  have h1 := measurable_setIntegral_Ioc hG (lo := fun _ => (0 : ℝ)) (hi := fun p => p.2)
    measurable_const measurable_snd
  have h2 := measurable_setIntegral_Ioc hG (lo := fun p => p.2) (hi := fun _ => (0 : ℝ))
    measurable_snd measurable_const
  exact h1.sub h2

theorem measurable_markedShift
    (hd : ∀ x y, Measurable (fun p : Config × ℝ => deriv (fun r => B p.1 r x y) p.2))
    (L : Config → ℝ) (z : Vertex) : Measurable (markedShift L B z) := by
  have e : ∀ f : Config × ℝ → ℝ, Measurable f → Measurable (fun p : LevelBase => f (p.1, p.2.1)) :=
    fun f hf => hf.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  exact (measurable_latticeShift z).comp measurable_fst |>.prodMk
    ((e _ (measurable_rParam hd L z)).prodMk
      ((measurable_snd.comp measurable_snd).sub (e _ (measurable_profile hd z)) |>.div
        (e _ (measurable_mShift hd z))))

end AhlbergHoffman.A2.PartB.CornerFlux.Marked
