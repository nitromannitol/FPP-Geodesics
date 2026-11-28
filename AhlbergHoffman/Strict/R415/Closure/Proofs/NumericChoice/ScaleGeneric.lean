/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Extraction.Scale
import AhlbergHoffman.Strict.MI.AllPairs.Geometry
import AhlbergHoffman.Strict.Roads.Geometry
import Mathlib.Tactic

/-! # The extraction scale conditions for a general frame

The large-`n` part of `Recipes.Extraction.Scale`, in which the link frame of orientation `o`
and the thin frame `b.g.frame` are replaced by one frame `φ`, and the
plan's thin shape by a thin shape `θ`; the source witness uses `φ = orientedFrame b.g o`. The
proofs are those of `Recipes.Extraction.Scale`, which only use the rate inequalities (`RateFacts`).
-/

@[expose] public noncomputable section

open Filter Topology Finset

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.NumericChoice

open _root_.AhlbergHoffman.Strict.R415.Integrator AhlbergHoffman.Strict.R415.Recipes.Extraction

/-- The column count `j_n` for the frame `φ`. -/
abbrev colCountF {μ : PlaneNorm} {f : FlatFace μ} (φ : Plane ≃L[ℝ] (Fin 2 → ℝ)) (b : Plan f)
    (o : Fin 2) (n : ℕ) : ℕ :=
  (⌊φ ((1 / (n : ℝ)) • toPlane (target b o n)) 0 + 1 / 2⌋).toNat

structure RateFacts {μ : PlaneNorm} {f : FlatFace μ} (b : Plan f) (o : Fin 2) (θ : Recipes.Access.ThinShape)
    (ch : ExtractionChoices) (φ : Plane ≃L[ℝ] (Fin 2 → ℝ))
    (α Klen : ℝ) : Prop where
  L_ge : 2 ≤ b.lengthPower
  α_nonneg : 0 ≤ α
  α_lt : α < 1
  Lα : ((b.lengthPower : ℝ) + 1) * α < b.lengthPower
  Klen_nonneg : 0 ≤ Klen
  K_pos : 0 < ch.K
  c₁_pos : 0 < ch.c₁
  θh_pos : 0 < ch.θh
  lam_nonneg : 0 ≤ ch.lam
  lam_small : 6 * ch.lam < min (ch.c₁ / 2) 1 * ch.θh
  B_nonneg : 0 ≤ ch.B
  B_bound : ∀ S : ℝ, 0 ≤ S → |μ.1 (toPlane (Geometry.nearestVertex (S • (orientEnd f o)))) -
    f.h (toPlane (Geometry.nearestVertex (S • (orientEnd f o))))| ≤ ch.B
  ϱ_pos : 0 < ch.ϱ
  σ_pos : 0 < ch.σ
  bb_gt : ch.σ / 2 < ch.bb
  cμ_pos : 0 < ch.cμ
  εy_nonneg : 0 ≤ ch.εy
  εf_nonneg : 0 ≤ ch.εf
  dmod_pos : 0 < ch.dmod
  δ_pos : 0 < ch.δ
  η_pos : 0 < ch.η
  ε_nonneg : 0 ≤ ch.ε
  ρs_nonneg : 0 ≤ ch.ρs
  e_pos : 0 < b.e
  s_nonneg : 0 ≤ (b.g.s : ℝ)
  H_nonneg : 0 ≤ θ.H
  c_nonneg : 0 ≤ θ.c
  frame_pos : 0 < φ (orientEnd f o) 0
  var_rate : variationRate φ ch.σ ch.bb ch.εy b.g.s ch.cμ ch.εf < ch.V'
  marked_rate : variationRate φ ch.σ ch.bb ch.εy b.g.s ch.cμ ch.εf +
    3 * badFineRate φ ch.εf ch.cμ ch.ϱ < ch.A'
  size_rate : rowSizeRate φ b.g.s ch.σ Klen (planeL1 (orientEnd f o)) < ch.R'
  irr : (1 + ((⌈2 * ch.K⌉₊ + 1 : ℕ) : ℝ)) * ch.A' < b.a₀
  omission : ((1 + b.q) * (⌈2 * ch.K⌉₊ + 1 : ℕ) : ℝ) * ch.A' < ch.η * φ (orientEnd f o) 0
  var : ch.V' < ch.δ * φ (orientEnd f o) 0
  count : b.c + ((1 + b.q) * (⌈2 * ch.K⌉₊ + 1 : ℕ) : ℝ) * ch.A' < φ (orientEnd f o) 0
  box0 : eCoord θ.E 0 (φ (orientEnd f o)) < θ.c
  box1 : eCoord θ.E 1 (φ (orientEnd f o)) < θ.δ
  visit : matAbsSum θ.E * (eCoord θ.E 0 (φ (orientEnd f o)) +
    eCoord θ.E 1 (φ (orientEnd f o)) + 4 * θ.H *
      (Geometry.frameStepBound φ * (Klen * (planeL1 (orientEnd f o) + 1)) / ch.K)) < θ.c
  cols : φ (orientEnd f o) 0 < b.C
  εe : ch.ε * φ (orientEnd f o) 0 < b.e
  εν : ch.ε * φ (orientEnd f o) 0 < b.C * b.ν

section Scale

variable {μ : PlaneNorm} {f : FlatFace μ} (b : Plan f) (o : Fin 2) (θ : Recipes.Access.ThinShape)
  (ch : ExtractionChoices) (φ : Plane ≃L[ℝ] (Fin 2 → ℝ)) (α Klen : ℝ)

/-- The metric scale conditions of the record built from a fine partition. -/
structure MetricScaleF (n : ℕ) (β : ℝ) : Prop where
  hB : |μ.1 (toPlane (target b o n)) - f.h (toPlane (target b o n))| ≤ ch.B
  hbox : Klen * latticeL1 (target b o n) ≤ (n : ℝ) ^ ((b.lengthPower : ℝ) + 2)
  he₁ : (n : ℝ) ^ α + 2 * muMax μ ≤ ch.c₁ * (n : ℝ) / 2
  he₂ : 3 * ((n : ℝ) ^ α + 2 * muMax μ) ≤ (n : ℝ)
  hsmall : 3 * (((n : ℝ) ^ α + 2 * muMax μ) / (n : ℝ) + 2 * ch.lam) ≤ min (ch.c₁ / 2) 1 * ch.θh
  hcost : (latticeL1 (target b o n) ^ α + ch.B + 2 * ((n : ℝ) ^ α + 2 * muMax μ) + 2 * ch.lam * (n :
      ℝ)) / β ≤ b.e * scaleN b.lengthPower n

/-- The fine and row scale conditions of the record built from a fine partition. -/
structure FineScaleF (n : ℕ) : Prop where
  htargetf : ‖(1 / (n : ℝ)) • toPlane (target b o n) - (scaleN b.lengthPower n) • (orientEnd f o)‖ ≤ ch.dmod *
      scaleN b.lengthPower n
  hlowf : (1 - ch.dmod) * scaleN b.lengthPower n ≤ μ.1 ((1 / (n : ℝ)) • toPlane (target b o n))
  hexcess : μ.1 (toPlane (target b o n)) + latticeL1 (target b o n) ^ α ≤ (n : ℝ) * scaleN b.lengthPower
      n + (‖f.h‖ + ch.B + latticeL1 (target b o n) ^ α)
  hsmallf : ((‖f.h‖ + ch.B + latticeL1 (target b o n) ^ α) + fineSlack μ φ (n : ℝ) α *
      fineCountBound φ (n : ℝ) Klen (latticeL1 (target b o n)) ch.ϱ) / (n : ℝ) ≤ ch.dmod *
      scaleN b.lengthPower n
  hA : rowVariationBound φ ch.σ ch.bb ch.εy (fineLengthBound (scaleN b.lengthPower n) (‖f.h‖
      + ch.B + latticeL1 (target b o n) ^ α) (fineSlack μ φ (n : ℝ) α) (fineCountBound
      φ (n : ℝ) Klen (latticeL1 (target b o n)) ch.ϱ) (n : ℝ)) (b.g.s : ℝ) ch.cμ ch.εf (scaleN
      b.lengthPower n) + 3 * badFineBound φ ch.εf (scaleN b.lengthPower n) ch.cμ ch.ϱ ≤
      ch.A' * scaleN b.lengthPower n
  hV : rowVariationBound φ ch.σ ch.bb ch.εy (fineLengthBound (scaleN b.lengthPower n) (‖f.h‖
      + ch.B + latticeL1 (target b o n) ^ α) (fineSlack μ φ (n : ℝ) α) (fineCountBound
      φ (n : ℝ) Klen (latticeL1 (target b o n)) ch.ϱ) (n : ℝ)) (b.g.s : ℝ) ch.cμ ch.εf (scaleN
      b.lengthPower n) ≤ ch.V' * scaleN b.lengthPower n
  hR : rowSizeBound φ (b.g.s : ℝ) ch.σ ch.bb (n : ℝ) Klen (latticeL1 (target b o n)) ≤ ch.R' *
      scaleN b.lengthPower n

/-- The column conditions of the record built from a fine partition and of the extraction
inputs. -/
structure ColumnScaleF (n : ℕ) : Prop where
  hJ0 : 0 ≤ ⌊φ ((1 / (n : ℝ)) • toPlane (target b o n)) 0 + 1 / 2⌋
  hirr : 3 * badBudget μ φ (n : ℝ) α Klen (latticeL1 (target b o n)) ch.B ch.K ch.c₁ / ch.θh +
      ch.A' * scaleN b.lengthPower n + (⌈2 * ch.K⌉₊ + 1 : ℕ) * (2 + ch.A' * scaleN b.lengthPower n +
      3 * badBudget μ φ (n : ℝ) α Klen (latticeL1 (target b o n)) ch.B ch.K ch.c₁ / ch.θh) ≤
      b.a₀ * scaleN b.lengthPower n
  homit : ((1 + b.q) * (⌈2 * ch.K⌉₊ + 1 : ℕ) : ℝ) * (2 + ch.A' * scaleN b.lengthPower n + 3 *
      badBudget μ φ (n : ℝ) α Klen (latticeL1 (target b o n)) ch.B ch.K ch.c₁ / ch.θh) ≤ ch.η
      * colCountF φ b o n
  hvar : ch.V' * scaleN b.lengthPower n ≤ ch.δ * colCountF φ b o n
  hrowb : ch.R' * scaleN b.lengthPower n ≤ (colCountF φ b o n : ℝ) ^ (2 : ℝ)
  hcount : b.c * scaleN b.lengthPower n ≤ (colCountF φ b o n : ℝ) - ((1 + b.q) * (⌈2 * ch.K⌉₊ + 1 : ℕ) :
      ℝ) * (2 + ch.A' * scaleN b.lengthPower n + 3 * badBudget μ φ (n : ℝ) α Klen (latticeL1
      (target b o n)) ch.B ch.K ch.c₁ / ch.θh)
  hεe : ch.ε * colCountF φ b o n ≤ b.e * scaleN b.lengthPower n
  hcolsC : (colCountF φ b o n : ℝ) ≤ b.C * scaleN b.lengthPower n
  hεν : ch.ε * colCountF φ b o n ≤ b.C * scaleN b.lengthPower n * b.ν
  hN₀ : ch.N₀ ≤ colCountF φ b o n
  hfar : ch.K ≤ ‖φ ((1 / (n : ℝ)) • toPlane (target b o n))‖

/-- The thin-shape conditions of the record built from a fine partition. -/
structure ThinScaleF (n : ℕ) : Prop where
  hbox0 : eCoord θ.E 0 (φ ((1 / (n : ℝ)) • toPlane (target b o n))) + matAbsSum
      θ.E⁻¹ * (2 * ch.K + ch.ρs) ≤ θ.c * scaleN b.lengthPower n + θ.H
  hbox1 : eCoord θ.E 1 (φ ((1 / (n : ℝ)) • toPlane (target b o n))) + matAbsSum
      θ.E⁻¹ * (2 * ch.K + ch.ρs) ≤ θ.δ * scaleN b.lengthPower n + θ.H
  hvisit : matAbsSum θ.E * (eCoord θ.E 0 (φ ((1 / (n : ℝ)) • toPlane
      (target b o n))) + eCoord θ.E 1 (φ ((1 / (n : ℝ)) • toPlane (target b o n))) + 2
      * matAbsSum θ.E⁻¹ * (2 * ch.K + ch.ρs) + 4 * θ.H *
      (Geometry.frameStepBound φ * (Klen * latticeL1 (target b o n)) / ((n : ℝ) * ch.K))) ≤
      θ.c * (n ^ b.lengthPower + 1 : ℕ)

end Scale

section Eventually

variable {μ : PlaneNorm} {f : FlatFace μ} {b : Plan f} {o : Fin 2} {θ : Recipes.Access.ThinShape}
  {ch : ExtractionChoices} {φ : Plane ≃L[ℝ] (Fin 2 → ℝ)}
  {α Klen : ℝ}

theorem RateFacts.L_one (hr : RateFacts b o θ ch φ α Klen) : 1 ≤ b.lengthPower :=
  le_trans (by norm_num) hr.L_ge

theorem RateFacts.α_lt_L (hr : RateFacts b o θ ch φ α Klen) : α < (b.lengthPower : ℝ) := by
  have : (2 : ℝ) ≤ b.lengthPower := by exact_mod_cast hr.L_ge
  linarith [hr.α_lt]

theorem RateFacts.smallScale_badBudget (hr : RateFacts b o θ ch φ α Klen) :
    SmallScale b.lengthPower (fun n =>
      badBudget μ φ (n : ℝ) α Klen (latticeL1 (target b o n)) ch.B ch.K ch.c₁) :=
  fun _ hε => eventually_badBudget_le (orientEnd f o) b.lengthPower φ hr.α_nonneg hr.α_lt hr.Lα
    hr.L_one hr.Klen_nonneg hr.K_pos hr.c₁_pos hε

theorem RateFacts.smallScale_fineExtra (hr : RateFacts b o θ ch φ α Klen) :
    SmallScale b.lengthPower (fun n => (‖f.h‖ + ch.B + latticeL1 (target b o n) ^ α +
      fineSlack μ φ (n : ℝ) α *
        fineCountBound φ (n : ℝ) Klen (latticeL1 (target b o n)) ch.ϱ) / (n : ℝ)) :=
  fun _ hε => eventually_fineExtra_le (orientEnd f o) b.lengthPower φ ‖f.h‖ hr.α_nonneg hr.α_lt hr.Lα
    hr.L_one hr.Klen_nonneg hr.ϱ_pos hε

/-- The metric scale conditions hold for large `n`, for every road law with `β ≥ c₀`. -/
theorem eventually_metricScale (hr : RateFacts b o θ ch φ α Klen) {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∀ᶠ n : ℕ in atTop, ∀ β : ℝ, c₀ ≤ β → MetricScaleF b o ch α Klen n β := by
  have hm := AllPairs.muMax_nonneg μ
  have hL1 := hr.L_one
  have hgap : 0 < (min (ch.c₁ / 2) 1 * ch.θh - 6 * ch.lam) / 3 := by linarith [hr.lam_small]
  have hX : SmallScale b.lengthPower (fun n => latticeL1 (target b o n) ^ α + ch.B +
      2 * ((n : ℝ) ^ α + 2 * muMax μ) + 2 * ch.lam * (n : ℝ)) := by
    have h := ((((smallScale_target_rpow (orientEnd f o) hr.α_nonneg hr.Lα).add
      (smallScale_const hL1 ch.B)).add
      ((smallScale_rpow hr.α_lt_L).const_mul (by norm_num : (0 : ℝ) ≤ 2))).add
      (smallScale_const hL1 (4 * muMax μ))).add
      ((smallScale_natCast hr.L_ge).const_mul (by linarith [hr.lam_nonneg] : (0 : ℝ) ≤ 2 * ch.lam))
    exact h.mono (Eventually.of_forall fun n => le_of_eq (by ring))
  filter_upwards [eventually_box (orientEnd f o) b.lengthPower Klen,
    eventually_rpow_add_le hr.α_lt (2 * muMax μ) (half_pos hr.c₁_pos),
    eventually_rpow_add_le hr.α_lt (2 * muMax μ) (by norm_num : (0 : ℝ) < 1 / 3),
    eventually_rpow_add_le hr.α_lt (2 * muMax μ) hgap,
    hX (b.e * c₀) (mul_pos hr.e_pos hc₀), eventually_ge_atTop 1] with n h1 h2 h3 h4 h5 hn
  intro β hβ
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hβ0 : 0 < β := hc₀.trans_le hβ
  refine ⟨hr.B_bound (((n * n ^ b.lengthPower : ℕ) : ℕ) : ℝ) (Nat.cast_nonneg _), h1,
    by linarith, by linarith, ?_, ?_⟩
  · have : ((n : ℝ) ^ α + 2 * muMax μ) / n ≤ (min (ch.c₁ / 2) 1 * ch.θh - 6 * ch.lam) / 3 :=
      (div_le_iff₀ hn0).2 (by linarith)
    linarith
  · have hr0 := Real.rpow_nonneg (latticeL1_target_nonneg (orientEnd f o) b.lengthPower n) α
    have hr1 := Real.rpow_nonneg hn0.le α
    have hB0 := hr.B_nonneg
    have hl0 := hr.lam_nonneg
    have hX0 : 0 ≤ latticeL1 (target b o n) ^ α + ch.B + 2 * ((n : ℝ) ^ α + 2 * muMax μ) +
        2 * ch.lam * (n : ℝ) := by positivity
    rw [div_le_iff₀ hβ0]
    have hN0 : 0 ≤ scaleN b.lengthPower n := Nat.cast_nonneg _
    have := mul_le_mul_of_nonneg_left hβ (mul_nonneg hr.e_pos.le hN0)
    linarith

/-- The fine and row scale conditions hold for large `n`. -/
theorem eventually_fineScale (hr : RateFacts b o θ ch φ α Klen) :
    ∀ᶠ n : ℕ in atTop, FineScaleF b o ch φ α Klen n := by
  have hm := AllPairs.muMax_nonneg μ
  have hL1 := hr.L_one
  have hκV : 0 < 1 + ch.σ / (ch.bb - ch.σ / 2) := by
    have : 0 < ch.bb - ch.σ / 2 := by linarith [hr.bb_gt]
    have := hr.σ_pos
    positivity
  have hcV : 0 ≤ (1 + ch.σ / (ch.bb - ch.σ / 2)) * ch.εy / ch.σ := by
    have := hr.σ_pos; have := hr.εy_nonneg; positivity
  have hV := (hr.smallScale_fineExtra.const_mul hcV).add
    (smallScale_const hL1 ((1 + ch.σ / (ch.bb - ch.σ / 2)) * (ch.σ / 2) / ch.σ))
  have hA := hV.add (smallScale_const hL1 3)
  have hgV : 0 < ch.V' - variationRate φ ch.σ ch.bb ch.εy b.g.s ch.cμ ch.εf := by
    linarith [hr.var_rate]
  have hgA : 0 < ch.A' - (variationRate φ ch.σ ch.bb ch.εy b.g.s ch.cμ ch.εf +
      3 * badFineRate φ ch.εf ch.cμ ch.ϱ) := by linarith [hr.marked_rate]
  have hgR : 0 < ch.R' - rowSizeRate φ b.g.s ch.σ Klen (planeL1 (orientEnd f o)) := by
    linarith [hr.size_rate]
  filter_upwards [eventually_const_le_scale hL1 1 hr.dmod_pos,
    eventually_const_le_scale hL1 ‖f.h‖ hr.dmod_pos,
    hr.smallScale_fineExtra ch.dmod hr.dmod_pos, hV _ hgV, hA _ hgA,
    eventually_const_le_scale hL1 (ch.bb / ch.σ) hgR, eventually_ge_atTop 1]
    with n h1 h2 h3 h4 h5 h6 hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hinv : 1 / (n : ℝ) ≤ 1 := by rw [div_le_one hn0]; exact hn1
  have hw := norm_scaledTarget_sub_le (orientEnd f o) b.lengthPower hn
  refine ⟨by linarith, ?_, ?_, h3, ?_, ?_, ?_⟩
  · -- the norm of the scaled target
    have hdom := f.dominated ((1 / (n : ℝ)) • toPlane (target b o n))
    have hsplit : f.h ((1 / (n : ℝ)) • toPlane (target b o n)) = scaleN b.lengthPower n +
        f.h ((1 / (n : ℝ)) • toPlane (target b o n) - scaleN b.lengthPower n • (orientEnd f o)) := by
      rw [map_sub, map_smul f.h (scaleN b.lengthPower n) (orientEnd f o), h_orientEnd f o,
        smul_eq_mul, mul_one]
      ring
    have hop := f.h.le_opNorm ((1 / (n : ℝ)) • toPlane (target b o n) - scaleN b.lengthPower n • (orientEnd f o))
    rw [Real.norm_eq_abs] at hop
    have hop2 := (abs_le.1 hop).1
    have hop3 := mul_le_mul_of_nonneg_left (hw.trans hinv) (norm_nonneg f.h)
    linarith
  · -- the excess
    have hB : |μ.1 (toPlane (target b o n)) - f.h (toPlane (target b o n))| ≤ ch.B :=
      hr.B_bound (((n * n ^ b.lengthPower : ℕ) : ℕ) : ℝ) (Nat.cast_nonneg _)
    have hB' := (abs_le.1 hB).2
    have hS : (((n * n ^ b.lengthPower : ℕ) : ℕ) : ℝ) = (n : ℝ) * scaleN b.lengthPower n := by
      push_cast; ring
    have hsplit : f.h (toPlane (target b o n)) = (((n * n ^ b.lengthPower : ℕ) : ℕ) : ℝ) +
        f.h (toPlane (target b o n) - (((n * n ^ b.lengthPower : ℕ) : ℕ) : ℝ) • (orientEnd f o)) := by
      rw [map_sub, map_smul f.h ((((n * n ^ b.lengthPower : ℕ) : ℕ) : ℝ)) (orientEnd f o),
        h_orientEnd f o, smul_eq_mul, mul_one]
      ring
    have hop := f.h.le_opNorm (toPlane (target b o n) - (((n * n ^ b.lengthPower : ℕ) : ℕ) : ℝ) • (orientEnd f o))
    rw [Real.norm_eq_abs] at hop
    have hop2 := (abs_le.1 hop).2
    have hop3 : ‖f.h‖ * ‖toPlane (target b o n) - (((n * n ^ b.lengthPower : ℕ) : ℕ) : ℝ) • (orientEnd f o)‖ ≤
        ‖f.h‖ * 1 :=
      mul_le_mul_of_nonneg_left (norm_target_sub_le (orientEnd f o) b.lengthPower n) (norm_nonneg f.h)
    rw [hS] at hsplit hop2 hop3
    linarith
  · -- the marked count
    rw [rowVariationBound_eq, badFineBound_eq]
    linarith
  · -- the row variation
    rw [rowVariationBound_eq]
    linarith
  · -- the row size
    have hfs : 0 ≤ Geometry.frameStepBound φ :=
      zero_le_one.trans (Geometry.one_le_frameStepBound _)
    have hfrac : Geometry.frameStepBound φ / n * (Klen * latticeL1 (target b o n)) ≤
        Geometry.frameStepBound φ * (Klen * (planeL1 (orientEnd f o) + 1)) * scaleN b.lengthPower n := by
      have h := mul_le_mul_of_nonneg_left (latticeL1_target_le (orientEnd f o) b.lengthPower hn)
        (mul_nonneg hfs hr.Klen_nonneg)
      rw [div_mul_eq_mul_div, div_le_iff₀ hn0]
      linarith
    unfold rowSizeBound
    rw [div_le_iff₀ hr.σ_pos]
    have hs1 : 0 ≤ (b.g.s : ℝ) + 1 := by linarith [hr.s_nonneg]
    have h7 := mul_le_mul_of_nonneg_left hfrac hs1
    have h8 : rowSizeRate φ b.g.s ch.σ Klen (planeL1 (orientEnd f o)) * ch.σ =
        ((b.g.s : ℝ) + 1) * (Geometry.frameStepBound φ * (Klen * (planeL1 (orientEnd f o) + 1))) := by
      unfold rowSizeRate; field_simp [hr.σ_pos.ne']
    have h9 := mul_le_mul_of_nonneg_left h6 hr.σ_pos.le
    have h10 : ch.σ * (ch.bb / ch.σ) = ch.bb := by field_simp [hr.σ_pos.ne']
    nlinarith

/-- The column count is within `‖φ‖ + 1/2` of `N φ(a)₀`. -/
theorem colCountF_bounds (b : Plan f) (o : Fin 2) (φ : Plane ≃L[ℝ] (Fin 2 → ℝ)) {n : ℕ} (hn : 1 ≤ n) :
    scaleN b.lengthPower n * φ (orientEnd f o) 0 - ‖(φ : Plane →L[ℝ] (Fin 2 → ℝ))‖ - 1 / 2 ≤
      (colCountF φ b o n : ℝ) ∧
    (‖(φ : Plane →L[ℝ] (Fin 2 → ℝ))‖ ≤ scaleN b.lengthPower n * φ (orientEnd f o) 0 →
      0 ≤ ⌊φ ((1 / (n : ℝ)) • toPlane (target b o n)) 0 + 1 / 2⌋ ∧
      (colCountF φ b o n : ℝ) ≤ scaleN b.lengthPower n * φ (orientEnd f o) 0 +
        ‖(φ : Plane →L[ℝ] (Fin 2 → ℝ))‖ + 1 / 2) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h := abs_le.1 ((abs_frame_target_sub_le (orientEnd f o) b.lengthPower φ hn 0).trans
    (div_le_self (norm_nonneg _) hn1))
  obtain ⟨h1, h2⟩ := toNat_floor_half_bounds (φ ((1 / (n : ℝ)) • toPlane (target b o n)) 0)
  refine ⟨by linarith [h.1], fun hφ => ?_⟩
  have h0 : 0 ≤ φ ((1 / (n : ℝ)) • toPlane (target b o n)) 0 + 1 / 2 := by linarith [h.1]
  exact ⟨Int.floor_nonneg.2 h0, by linarith [h2 h0, h.2]⟩

/-- The column conditions hold for large `n`. -/
theorem eventually_columnScale (hr : RateFacts b o θ ch φ α Klen) :
    ∀ᶠ n : ℕ in atTop, ColumnScaleF b o ch φ α Klen n := by
  have hL1 := hr.L_one
  have ha0 := hr.frame_pos
  have hφ0 := norm_nonneg (φ : Plane →L[ℝ] (Fin 2 → ℝ))
  have hCj0 : (0 : ℝ) ≤ ((⌈2 * ch.K⌉₊ + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hQ0 : (0 : ℝ) ≤ ((1 + b.q) * (⌈2 * ch.K⌉₊ + 1 : ℕ) : ℝ) := by positivity
  have hθ0 := hr.θh_pos
  have hbad := hr.smallScale_badBudget
  have hb3 : SmallScale b.lengthPower (fun n => 3 *
      badBudget μ φ (n : ℝ) α Klen (latticeL1 (target b o n)) ch.B ch.K ch.c₁ / ch.θh) :=
    (hbad.const_mul (by positivity : (0 : ℝ) ≤ 3 / ch.θh)).mono
      (Eventually.of_forall fun n => le_of_eq (by ring))
  -- the bad-piece terms of the three counts
  have hS1 := (hb3.const_mul (by positivity : (0 : ℝ) ≤ 1 + ((⌈2 * ch.K⌉₊ + 1 : ℕ) : ℝ))).add
    (smallScale_const hL1 (2 * ((⌈2 * ch.K⌉₊ + 1 : ℕ) : ℝ)))
  have hS2 := (hb3.const_mul hQ0).add
    (smallScale_const hL1 (((1 + b.q) * (⌈2 * ch.K⌉₊ + 1 : ℕ) : ℝ) * 2 +
      ch.η * (‖(φ : Plane →L[ℝ] (Fin 2 → ℝ))‖ + 1 / 2)))
  have hS3 := (hb3.const_mul hQ0).add
    (smallScale_const hL1 (((1 + b.q) * (⌈2 * ch.K⌉₊ + 1 : ℕ) : ℝ) * 2 +
      (‖(φ : Plane →L[ℝ] (Fin 2 → ℝ))‖ + 1 / 2)))
  have g1 : 0 < b.a₀ - (1 + ((⌈2 * ch.K⌉₊ + 1 : ℕ) : ℝ)) * ch.A' := by linarith [hr.irr]
  have g2 : 0 < ch.η * φ (orientEnd f o) 0 - ((1 + b.q) * (⌈2 * ch.K⌉₊ + 1 : ℕ) : ℝ) * ch.A' := by
    linarith [hr.omission]
  have g3 : 0 < φ (orientEnd f o) 0 - b.c - ((1 + b.q) * (⌈2 * ch.K⌉₊ + 1 : ℕ) : ℝ) * ch.A' := by
    linarith [hr.count]
  have g4 : 0 < ch.δ * φ (orientEnd f o) 0 - ch.V' := by linarith [hr.var]
  have g5 : 0 < b.e - ch.ε * φ (orientEnd f o) 0 := by linarith [hr.εe]
  have g6 : 0 < b.C - φ (orientEnd f o) 0 := by linarith [hr.cols]
  have g7 : 0 < b.C * b.ν - ch.ε * φ (orientEnd f o) 0 := by linarith [hr.εν]
  have ha2 : 0 < (φ (orientEnd f o) 0 / 2) ^ 2 := by positivity
  filter_upwards [eventually_const_le_scale hL1 ‖(φ : Plane →L[ℝ] (Fin 2 → ℝ))‖ ha0,
    hS1 _ g1, hS2 _ g2, hS3 _ g3,
    eventually_const_le_scale hL1 (ch.δ * (‖(φ : Plane →L[ℝ] (Fin 2 → ℝ))‖ + 1 / 2)) g4,
    eventually_const_le_scale hL1 (‖(φ : Plane →L[ℝ] (Fin 2 → ℝ))‖ + 1 / 2)
      (half_pos ha0),
    eventually_const_le_scale hL1 ch.R' ha2,
    eventually_const_le_scale hL1 (ch.ε * (‖(φ : Plane →L[ℝ] (Fin 2 → ℝ))‖ + 1 / 2)) g5,
    eventually_const_le_scale hL1 (‖(φ : Plane →L[ℝ] (Fin 2 → ℝ))‖ + 1 / 2) g6,
    eventually_const_le_scale hL1 (ch.ε * (‖(φ : Plane →L[ℝ] (Fin 2 → ℝ))‖ + 1 / 2)) g7,
    eventually_const_le_scale hL1 ((ch.N₀ : ℝ) + ‖(φ : Plane →L[ℝ] (Fin 2 → ℝ))‖ + 1 / 2)
      ha0,
    eventually_const_le_scale hL1 (ch.K + ‖(φ : Plane →L[ℝ] (Fin 2 → ℝ))‖) ha0,
    eventually_ge_atTop 1] with n h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 hn
  obtain ⟨hJlow, hJup⟩ := colCountF_bounds b o φ hn
  have hφ : ‖(φ : Plane →L[ℝ] (Fin 2 → ℝ))‖ ≤ scaleN b.lengthPower n * φ (orientEnd f o) 0 := by
    linarith
  obtain ⟨hJ0, hJhigh⟩ := hJup hφ
  have hN0 : 0 ≤ scaleN b.lengthPower n := Nat.cast_nonneg _
  have hη := mul_le_mul_of_nonneg_left hJlow hr.η_pos.le
  have hδ := mul_le_mul_of_nonneg_left hJlow hr.δ_pos.le
  have hε := mul_le_mul_of_nonneg_left hJhigh hr.ε_nonneg
  refine ⟨hJ0, by linarith, by linarith, by linarith, ?_, by linarith, by linarith, by linarith,
    by linarith, ?_, ?_⟩
  · have hJ2 : φ (orientEnd f o) 0 / 2 * scaleN b.lengthPower n ≤ (colCountF φ b o n : ℝ) := by linarith
    have hsq := pow_le_pow_left₀ (by positivity) hJ2 2
    have hR := mul_le_mul_of_nonneg_right h6 hN0
    rw [Real.rpow_two]
    nlinarith
  · have : (ch.N₀ : ℝ) ≤ (colCountF φ b o n : ℝ) := by linarith
    exact_mod_cast this
  · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hx := (abs_le.1 ((abs_frame_target_sub_le (orientEnd f o) b.lengthPower φ hn 0).trans
      (div_le_self (norm_nonneg _) hn1))).1
    have hco : φ ((1 / (n : ℝ)) • toPlane (target b o n)) 0 ≤
        ‖φ ((1 / (n : ℝ)) • toPlane (target b o n))‖ :=
      (le_abs_self _).trans (by
        rw [← Real.norm_eq_abs]; exact norm_le_pi_norm _ 0)
    linarith

/-- The thin-shape conditions hold for large `n`. -/
theorem eventually_thinScale (hr : RateFacts b o θ ch φ α Klen) :
    ∀ᶠ n : ℕ in atTop, ThinScaleF b o θ ch φ Klen n := by
  have hL1 := hr.L_one
  have hmi := matAbsSum_nonneg θ.E⁻¹
  have hmE := matAbsSum_nonneg θ.E
  have hφ0 := norm_nonneg (φ : Plane →L[ℝ] (Fin 2 → ℝ))
  have hH0 := hr.H_nonneg
  have g0 : 0 < θ.c - eCoord θ.E 0 (φ (orientEnd f o)) := by linarith [hr.box0]
  have g1 : 0 < θ.δ - eCoord θ.E 1 (φ (orientEnd f o)) := by linarith [hr.box1]
  have g2 : 0 < θ.c - matAbsSum θ.E * (eCoord θ.E 0 (φ (orientEnd f o)) +
      eCoord θ.E 1 (φ (orientEnd f o)) + 4 * θ.H *
        (Geometry.frameStepBound φ * (Klen * (planeL1 (orientEnd f o) + 1)) / ch.K)) := by
    linarith [hr.visit]
  filter_upwards [eventually_const_le_scale hL1 (matAbsSum θ.E⁻¹ *
      ‖(φ : Plane →L[ℝ] (Fin 2 → ℝ))‖ + matAbsSum θ.E⁻¹ * (2 * ch.K + ch.ρs)) g0,
    eventually_const_le_scale hL1 (matAbsSum θ.E⁻¹ *
      ‖(φ : Plane →L[ℝ] (Fin 2 → ℝ))‖ + matAbsSum θ.E⁻¹ * (2 * ch.K + ch.ρs)) g1,
    eventually_const_le_scale hL1 (matAbsSum θ.E * (2 * (matAbsSum θ.E⁻¹ *
      ‖(φ : Plane →L[ℝ] (Fin 2 → ℝ))‖) +
        2 * matAbsSum θ.E⁻¹ * (2 * ch.K + ch.ρs))) g2,
    eventually_ge_atTop 1] with n h0 h1 h2 hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hN0 : 0 ≤ scaleN b.lengthPower n := Nat.cast_nonneg _
  have hdiv : matAbsSum θ.E⁻¹ * (‖(φ : Plane →L[ℝ] (Fin 2 → ℝ))‖ / n) ≤
      matAbsSum θ.E⁻¹ * ‖(φ : Plane →L[ℝ] (Fin 2 → ℝ))‖ :=
    mul_le_mul_of_nonneg_left (div_le_self hφ0 hn1) hmi
  have e0 := (abs_le.1 (abs_eCoord_target_sub_le (orientEnd f o) b.lengthPower φ θ.E hn 0)).2
  have e1 := (abs_le.1 (abs_eCoord_target_sub_le (orientEnd f o) b.lengthPower φ θ.E hn 1)).2
  refine ⟨by linarith, by linarith, ?_⟩
  have hfrac := frac_target_le (orientEnd f o) b.lengthPower φ hr.Klen_nonneg hr.K_pos hn
  have hfrac' := mul_le_mul_of_nonneg_left hfrac (by positivity : (0 : ℝ) ≤ 4 * θ.H)
  have hinner : eCoord θ.E 0 (φ ((1 / (n : ℝ)) • toPlane (target b o n))) +
      eCoord θ.E 1 (φ ((1 / (n : ℝ)) • toPlane (target b o n))) +
      2 * matAbsSum θ.E⁻¹ * (2 * ch.K + ch.ρs) + 4 * θ.H *
        (Geometry.frameStepBound φ * (Klen * latticeL1 (target b o n)) / ((n : ℝ) * ch.K)) ≤
      (eCoord θ.E 0 (φ (orientEnd f o)) + eCoord θ.E 1 (φ (orientEnd f o)) +
        4 * θ.H * (Geometry.frameStepBound φ * (Klen * (planeL1 (orientEnd f o) + 1)) /
          ch.K)) * scaleN b.lengthPower n +
      (2 * (matAbsSum θ.E⁻¹ * ‖(φ : Plane →L[ℝ] (Fin 2 → ℝ))‖) +
        2 * matAbsSum θ.E⁻¹ * (2 * ch.K + ch.ρs)) := by
    linarith
  have hmul := mul_le_mul_of_nonneg_left hinner hmE
  have hcast : (((n ^ b.lengthPower + 1 : ℕ)) : ℝ) = scaleN b.lengthPower n + 1 := by
    push_cast; ring
  rw [hcast]
  have hc0 := hr.c_nonneg
  nlinarith

/-- **All scale conditions of the extraction hold for large `n`**, for every road law
with `β ≥ c₀`. -/
theorem eventually_scaleBounds (hr : RateFacts b o θ ch φ α Klen) {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∀ᶠ n : ℕ in atTop, (∀ β : ℝ, c₀ ≤ β → MetricScaleF b o ch α Klen n β) ∧
      FineScaleF b o ch φ α Klen n ∧ ColumnScaleF b o ch φ α Klen n ∧ ThinScaleF b o θ ch φ Klen n := by
  filter_upwards [eventually_metricScale hr hc₀, eventually_fineScale hr,
    eventually_columnScale hr, eventually_thinScale hr] with n h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

end Eventually

end AhlbergHoffman.Strict.R415.Closure.Proofs.NumericChoice
