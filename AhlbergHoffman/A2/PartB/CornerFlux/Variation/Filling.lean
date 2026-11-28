/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.CornerFlux.Variation.Gaps

/-! # Order and linearity of affine filling -/

@[expose] public section

open Set
open scoped Classical

namespace AhlbergHoffman.A2.PartB.CornerFlux

/-- Scalar coordinates of the same global affine filling. -/
noncomputable def fillScalar (K : Set ℝ) (f : ℝ → ℝ) (a b t : ℝ) : ℝ :=
  fillCocycle K (fun r _ _ => f r) a b t 0 0

theorem fillCocycle_apply (K : Set ℝ) (F : ℝ → Cocycle) (a b t : ℝ) (x y : Vertex) :
    fillCocycle K F a b t x y = fillScalar K (fun r => F r x y) a b t := by
  unfold fillScalar fillCocycle
  split_ifs <;> rfl

theorem fillScalar_eq_of_mem {K : Set ℝ} {f : ℝ → ℝ} {a b t : ℝ}
    (ht : t ∈ K) (htab : t ∈ Icc a b) : fillScalar K f a b t = f t :=
  congrArg (fun C => C 0 0) (fillCocycle_eq_of_mem ht htab)

theorem fillScalar_linear (K : Set ℝ) (f g : ℝ → ℝ) (a b c d t : ℝ) :
    fillScalar K (fun r => c * f r + d * g r) a b t =
      c * fillScalar K f a b t + d * fillScalar K g a b t := by
  unfold fillScalar fillCocycle
  split_ifs
  · rfl
  · dsimp only [affineCocycle]
    ring

theorem fillScalar_id {K : Set ℝ} (hK : IsClosed K) {a b t : ℝ}
    (ha : a ∈ K) (hb : b ∈ K) (ht : t ∈ Icc a b) : fillScalar K id a b t = t := by
  obtain ⟨_, _, _, hlt, htr, _⟩ := parameterGap_bracket hK ha hb ht
  simp only [fillScalar, fillCocycle, min_eq_left ht.2, max_eq_right ht.1]
  split_ifs with he
  · exact le_antisymm hlt (he ▸ htr)
  · dsimp only [affineCocycle, id_eq]
    field_simp [sub_ne_zero.mpr (Ne.symm he)]
    ring

theorem fillScalar_bounds {K : Set ℝ} (hK : IsClosed K) {f : ℝ → ℝ} {a b t : ℝ}
    (ha : a ∈ K) (hb : b ∈ K) (hf : MonotoneOn f K) (ht : t ∈ Icc a b) :
    f (parameterGapLeft K t) ≤ fillScalar K f a b t ∧
      fillScalar K f a b t ≤ f (parameterGapRight K t) := by
  obtain ⟨hlK, hrK, _, hlt, htr, _⟩ := parameterGap_bracket hK ha hb ht
  have hlr := hlt.trans htr
  have hfr := hf hlK hrK hlr
  simp only [fillScalar, fillCocycle, min_eq_left ht.2, max_eq_right ht.1]
  split_ifs with he
  · simp only [he, le_refl, true_and]
  · have hpos : 0 < parameterGapRight K t - parameterGapLeft K t :=
      sub_pos.mpr (lt_of_le_of_ne hlr he)
    have hα : 0 ≤ (parameterGapRight K t - t) /
        (parameterGapRight K t - parameterGapLeft K t) := div_nonneg (sub_nonneg.mpr htr) hpos.le
    have hβ : 0 ≤ (t - parameterGapLeft K t) /
        (parameterGapRight K t - parameterGapLeft K t) := div_nonneg (sub_nonneg.mpr hlt) hpos.le
    have hsum : (parameterGapRight K t - t) / (parameterGapRight K t - parameterGapLeft K t) +
        (t - parameterGapLeft K t) / (parameterGapRight K t - parameterGapLeft K t) = 1 := by
      rw [← add_div]
      convert div_self hpos.ne' using 2
      ring
    dsimp only [affineCocycle]
    constructor
    · calc
        _ = ((parameterGapRight K t - t) / (parameterGapRight K t - parameterGapLeft K t) +
            (t - parameterGapLeft K t) / (parameterGapRight K t - parameterGapLeft K t)) *
            f (parameterGapLeft K t) := by rw [hsum, one_mul]
        _ ≤ _ := by rw [add_mul]; exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hfr hβ)
    · calc
        _ ≤ ((parameterGapRight K t - t) / (parameterGapRight K t - parameterGapLeft K t) +
            (t - parameterGapLeft K t) / (parameterGapRight K t - parameterGapLeft K t)) *
            f (parameterGapRight K t) := by
          rw [add_mul]
          exact add_le_add (mul_le_mul_of_nonneg_left hfr hα) le_rfl
        _ = _ := by rw [hsum, one_mul]

/-- Affine filling preserves the order of any nondecreasing coordinate. -/
theorem monotoneOn_fillScalar {K : Set ℝ} (hK : IsClosed K) {f : ℝ → ℝ} {a b : ℝ}
    (ha : a ∈ K) (hb : b ∈ K) (hf : MonotoneOn f K) :
    MonotoneOn (fillScalar K f a b) (Icc a b) := by
  intro u hu v hv huv
  obtain ⟨hluK, hruK, _, hulu, huru, _⟩ := parameterGap_bracket hK ha hb hu
  obtain ⟨hlvK, hrvK, _, hvlv, hvrv, _⟩ := parameterGap_bracket hK ha hb hv
  by_cases hsep : parameterGapRight K u ≤ parameterGapLeft K v
  · exact (fillScalar_bounds hK ha hb hf hu).2.trans
      ((hf hruK hlvK hsep).trans (fillScalar_bounds hK ha hb hf hv).1)
  · have hov : parameterGapLeft K v < parameterGapRight K u := lt_of_not_ge hsep
    have hlvu : parameterGapLeft K v ≤ u := by
      by_contra h
      exact hsep (csInf_le (s := K ∩ Ici u) ⟨u, fun _ hx => hx.2⟩ ⟨hlvK, (lt_of_not_ge h).le⟩)
    have hvru : v ≤ parameterGapRight K u := by
      by_contra h
      have hle := le_csSup (s := K ∩ Iic v) ⟨v, fun _ hx => hx.2⟩ ⟨hruK, (lt_of_not_ge h).le⟩
      exact (not_le_of_gt hov) hle
    have hl : parameterGapLeft K u = parameterGapLeft K v := by
      apply le_antisymm
      · apply csSup_le (s := K ∩ Iic u) ⟨a, ha, hu.1⟩
        intro r hr
        exact le_csSup (s := K ∩ Iic v) ⟨v, fun _ hx => hx.2⟩ ⟨hr.1, hr.2.trans huv⟩
      · exact le_csSup (s := K ∩ Iic u) ⟨u, fun _ hx => hx.2⟩ ⟨hlvK, hlvu⟩
    have hr : parameterGapRight K u = parameterGapRight K v := by
      apply le_antisymm
      · apply le_csInf (s := K ∩ Ici v) ⟨b, hb, hv.2⟩
        intro r hrr
        exact csInf_le (s := K ∩ Ici u) ⟨u, fun _ hx => hx.2⟩ ⟨hrr.1, huv.trans hrr.2⟩
      · exact csInf_le (s := K ∩ Ici v) ⟨v, fun _ hx => hx.2⟩ ⟨hruK, hvru⟩
    have hlr : parameterGapLeft K u < parameterGapRight K u := hl.symm ▸ hov
    have hfu : fillScalar K f a b u =
        ((parameterGapRight K u - u) / (parameterGapRight K u - parameterGapLeft K u)) *
          f (parameterGapLeft K u) +
        ((u - parameterGapLeft K u) / (parameterGapRight K u - parameterGapLeft K u)) *
          f (parameterGapRight K u) := by
      simp only [fillScalar, fillCocycle, min_eq_left hu.2, max_eq_right hu.1,
        ite_eq_right hlr.ne, affineCocycle]
    have hfv : fillScalar K f a b v =
        ((parameterGapRight K u - v) / (parameterGapRight K u - parameterGapLeft K u)) *
          f (parameterGapLeft K u) +
        ((v - parameterGapLeft K u) / (parameterGapRight K u - parameterGapLeft K u)) *
          f (parameterGapRight K u) := by
      simp only [fillScalar, fillCocycle, min_eq_left hv.2, max_eq_right hv.1, ← hl, ← hr,
        ite_eq_right hlr.ne, affineCocycle]
    apply sub_nonneg.mp
    rw [hfu, hfv, show
      ((parameterGapRight K u - v) / (parameterGapRight K u - parameterGapLeft K u)) *
          f (parameterGapLeft K u) +
        ((v - parameterGapLeft K u) / (parameterGapRight K u - parameterGapLeft K u)) *
          f (parameterGapRight K u) -
      (((parameterGapRight K u - u) / (parameterGapRight K u - parameterGapLeft K u)) *
          f (parameterGapLeft K u) +
        ((u - parameterGapLeft K u) / (parameterGapRight K u - parameterGapLeft K u)) *
          f (parameterGapRight K u)) =
      ((v - u) / (parameterGapRight K u - parameterGapLeft K u)) *
        (f (parameterGapRight K u) - f (parameterGapLeft K u)) by ring]
    exact mul_nonneg (div_nonneg (sub_nonneg.mpr huv) (sub_pos.mpr hlr).le)
      (sub_nonneg.mpr (hf hluK hruK hlr.le))

end AhlbergHoffman.A2.PartB.CornerFlux
