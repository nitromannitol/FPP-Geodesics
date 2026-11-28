/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.AssumptionA1
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.BiDir
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Ordinary.Core.Law
public import AhlbergHoffman.Ordinary.Core.Terminal
public import AhlbergHoffman.Ordinary.Core.Excess
public import AhlbergHoffman.Infra.Shape.Cylinder
public import AhlbergHoffman.Infra.Shape.Lattice

import AhlbergHoffman.Ordinary.Obligations.BothArms.AdditiveBoundOnMarksAuxGeometry
import AhlbergHoffman.Ordinary.Obligations.BothArms.ExcessLeBusemannSum
import AhlbergHoffman.Ordinary.Obligations.Contact.ContactLimitOrder
import AhlbergHoffman.Ordinary.Obligations.BothArms.ContactLimitOrderLower
import AhlbergHoffman.Ordinary.Obligations.Contact.ContactLimitLinear
import AhlbergHoffman.Ordinary.Obligations.Contact.ExtremalContactLimits
import AhlbergHoffman.Ordinary.Obligations.Contact.OffsetEvent
import AhlbergHoffman.Ordinary.Obligations.BothArms.LowerOffsetEvent
import AhlbergHoffman.Bigeo.Part1.Obligations.Prelim

/-!
# The additive comparison for marked lines (13.1)

Source: Part I, Section 13 (Since the positive coefficient of q_i exceeds a and its negative coefficient exceeds -b, (8.2) gives P ≤ B_{q_i^+}, Q ≤ B_{q_i^-}; on a horizontal displacement the linear part of -(P + Q) is (b - a)(y₁ - x₁), its endpoint error is at most 2 e_C(N) in the block of (8.3), by (8.1)).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal
open AhlbergHoffman.Ordinary.AdditiveBoundOnMarksAux

namespace AhlbergHoffman.Ordinary

/-- **The additive comparison for marked lines (13.1)** (Part I, Section 13). Under the broader law, let `N` be a
set of marks with selected lines `qs ω` through the origin and coefficients `σ ω ∈ [lo, hi]`, such
that almost surely at a mark the line is an injective bigeodesic whose arms are Busemann-linear to `φ (σ ω)` and
`-φ (σ ω)` with directions in their contacts, and the offsets of (8.0) for `U` and for `{-u | u ∈ U}` are at most
`(k - 1)/2`. For `lo ≤ α ≤ β ≤ hi` there is an additive function `A` of pairs of row indices, growing at most like
`k (β - α)` per index, which bounds the excess of the line at a mark through the next mark whose coefficient also lies
in `(α, β)`. -/
theorem exists_additive_bound_of_marked_lines (P : Measure Config) [IsProbabilityMeasure P] (hP : BroaderLaw P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (lo hi : ℝ) (_hlh : lo < hi) (φ : ℝ → Plane →L[ℝ] ℝ) (U : Set Plane) (_hφ : ContinuousOn φ (Icc lo hi))
    (hφs : ∀ s ∈ Icc lo hi, IsSupporting μ (φ s) ∧ φ s (!₂[1, 0]) = s ∧ 0 < φ s (!₂[0, 1]) ∧
      contactArc μ (φ s) ⊆ U)
    (hU : IsCompact U) (hU1 : ∀ u ∈ U, ‖u‖ = 1 ∧ 0 < u 1)
    (_hUd : ∀ u ∈ U, ∀ g : Plane →L[ℝ] ℝ, HasFDerivAt (⇑μ.1) g u → contactArc μ g ⊆ U)
    (hord : ∀ s ∈ Icc lo hi, ∀ t ∈ Icc lo hi, s < t → ∀ u ∈ contactArc μ (φ s), ∀ v ∈ contactArc μ (φ t),
      u 0 * v 1 < v 0 * u 1)
    (k : ℕ) (hk : 0 < k) (θ : Config → Config) (hθ : θ = Shape.shift ((k : ℤ), 0)) (N : Set Config)
    (qs : Config → ℤ → ℤ × ℤ) (σ : Config → ℝ)
    (hN : ∀ᵐ ω ∂P, ω ∈ N → Function.Injective (qs ω) ∧ IsBigeodesic ω (qs ω) ∧ qs ω 0 = 0 ∧ σ ω ∈ Icc lo hi ∧
      BusemannLinearTo ω (fun j : ℕ => qs ω j) (φ (σ ω)) ∧
      BusemannLinearTo ω (fun j : ℕ => qs ω (-(j : ℤ))) (-φ (σ ω)) ∧
      dir (fun j : ℕ => qs ω j) ⊆ contactArc μ (φ (σ ω)) ∧
      dir (fun j : ℕ => qs ω (-(j : ℤ))) ⊆ contactArc μ (-φ (σ ω)) ∧
      (∀ᶠ z in toContact U, ∀ p : grid.Walk (0 : ℤ × ℤ) z, p.IsPath → IsGeodesic ω p →
        ∀ w ∈ p.support, w.2 ≤ (0 : ℤ × ℤ).2 → ‖toPlane (w - (0 : ℤ × ℤ))‖ ≤ (((k - 1) / 2 : ℕ) : ℝ)) ∧
      (∀ᶠ z in toContact {u : Plane | -u ∈ U}, ∀ p : grid.Walk (0 : ℤ × ℤ) z, p.IsPath → IsGeodesic ω p →
        ∀ w ∈ p.support, (0 : ℤ × ℤ).2 ≤ w.2 → ‖toPlane (w - (0 : ℤ × ℤ))‖ ≤ (((k - 1) / 2 : ℕ) : ℝ)))
    (α β : ℝ) (hα : lo ≤ α) (hαβ : α ≤ β) (hβ : β ≤ hi) :
    ∃ A : Config → ℕ → ℕ → ℝ, (∀ ω i j l, i ≤ j → j ≤ l → A ω i j + A ω j l = A ω i l) ∧
      (∀ᵐ ω ∂P, ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
        ∀ N' i j : ℕ, i ≤ j → j ≤ N' → A ω i j ≤ ((j - i : ℕ) : ℝ) * ((k : ℝ) * (β - α)) + N' * ε N') ∧
      ∀ᵐ ω ∂P, ∀ i j : ℕ, i < j → θ^[i] ω ∈ N → θ^[j] ω ∈ N → α < σ (θ^[i] ω) → σ (θ^[i] ω) < β →
        α < σ (θ^[j] ω) → σ (θ^[j] ω) < β →
          (⨅ N' : ℕ, passExcess (θ^[i] ω) ((((j - i : ℕ) : ℤ) * (k : ℤ), 0)) (qs (θ^[i] ω) (-(N' : ℤ)))
            (qs (θ^[i] ω) N')) ≤ A ω i j := by
  classical
  subst θ
  have hαI : α ∈ Icc lo hi := ⟨hα, hαβ.trans hβ⟩
  have hβI : β ∈ Icc lo hi := ⟨hα.trans hαβ, hβ⟩
  have hfa := (hφs α hαI).1
  have hfb := JointBorelFormTestAux.supporting_neg (hφs β hβI).1
  have hKa := Convex.isCompact_contactArc (μ := μ.1) (φ α)
  have hKb := Convex.isCompact_contactArc (μ := μ.1) (-φ β)
  have hnea := Convex.IsSupporting.contactArc_nonempty (μ := μ.1) hfa
  have hneb := Convex.IsSupporting.contactArc_nonempty (μ := μ.1) hfb
  have hex (ω : Config) (f : Plane →L[ℝ] ℝ) (hc : IsCompact (contactArc μ f))
      (hne : (contactArc μ f).Nonempty) :
      ∃ Pl, IsContactLimit ω (contactArc μ f) Pl := by
    obtain ⟨Pl, hPl, -⟩ := (exists_isContactLimit_eq_limsup_and_liminf ω _ hc hne
      (fun _ hu => hu.1) 0 0).1
    exact ⟨Pl, hPl⟩
  choose Pa hPa using fun ω => hex ω (φ α) hKa hnea
  choose Pb hPb using fun ω => hex ω (-φ β) hKb hneb
  let A : Config → ℕ → ℕ → ℝ := fun ω i j => -(Pa ω (row k i) (row k j) + Pb ω (row k i) (row k j))
  refine ⟨A, ?_, ?_, ?_⟩
  · intro ω i j l _ _
    dsimp [A]
    linarith only [(hPa ω).add (row k i) (row k j) (row k l),
      (hPb ω).add (row k i) (row k j) (row k l)]
  · filter_upwards [ae_abs_contactLimit_sub_le P hP μ hμ] with ω hlin
    have hd (f : Plane →L[ℝ] ℝ) (hf : IsSupporting μ f) :
        ∀ u ∈ contactArc μ f, ‖u‖ = 1 ∧ HasFDerivAt (⇑μ.1) f u := by
      intro u hu
      exact ⟨hu.1, ContactLimitOrderAux.hasFDerivAt_of_mem_contactArc hf
        (Main.differentiableAt_of_broaderLaw P hP μ hμ) hu⟩
    apply exists_error (A ω) (k * (β - α))
    · simp only [A, (hPa ω).self, (hPb ω).self, add_zero, neg_zero]
    · intro δ hδ
      have ha := hlin _ (φ α) hKa (hd _ hfa) _ (hPa ω) k (δ / 2) (by linarith)
      have hb := hlin _ (-φ β) hKb (hd _ hfb) _ (hPb ω) k (δ / 2) (by linarith)
      filter_upwards [ha, hb] with R haR hbR
      intro i j hij hj
      have hi : i ≤ R := hij.trans hj
      have hxi : Shape.supNorm (row k i) ≤ k * R := by
        rw [row_supNorm, Nat.mul_comm i]
        exact Nat.mul_le_mul_left k hi
      have hxj : Shape.supNorm (row k j) ≤ k * R := by
        rw [row_supNorm, Nat.mul_comm j]
        exact Nat.mul_le_mul_left k hj
      have ea := (abs_le.1 (haR _ _ hxi hxj)).1
      have eb := (abs_le.1 (hbR _ _ hxi hxj)).1
      rw [row_form k i j hij, (hφs α hαI).2.1] at ea
      rw [row_form k i j hij, neg_apply, (hφs β hβI).2.1] at eb
      dsimp [A]
      nlinarith only [ea, eb]
  · obtain ⟨F, hF, hiid⟩ := hP.exists_isIIDWeights
    have hmp := Shape.measurePreserving_shift hiid ((k : ℤ), 0)
    have hall := ae_all_iff.2 fun i : ℕ => (hmp.iterate i).quasiMeasurePreserving.ae hN
    filter_upwards [hall, ae_contactLimit_le_of_separated P hP μ hμ,
      ae_contactLimit_le_of_separated_lower P hP μ hμ] with ω hmark hup hlow
    intro i j hij hNi hNj hsi1 hsi2 _ _
    obtain ⟨hqi, hq, hq0, hsi, _, _, hdp, hdm, hia, hib⟩ := hmark i hNi
    obtain ⟨_, _, _, _, _, _, _, _, hja, hjb⟩ := hmark j hNj
    have hoffup (l : ℕ)
        (hl : ∀ᶠ z in toContact U, ∀ p : grid.Walk (0 : ℤ × ℤ) z, p.IsPath →
          IsGeodesic ((Shape.shift ((k : ℤ), 0))^[l] ω) p →
          ∀ w ∈ p.support, w.2 ≤ (0 : ℤ × ℤ).2 →
            ‖toPlane (w - (0 : ℤ × ℤ))‖ ≤ (((k - 1) / 2 : ℕ) : ℝ)) :
        ∀ᶠ z in toContact U, ∀ p : grid.Walk (row k l) z, p.IsPath → IsGeodesic ω p →
          ∀ w ∈ p.support, w.2 ≤ (row k l).2 →
            ‖toPlane (w - row k l)‖ ≤ (((k - 1) / 2 : ℕ) : ℝ) := by
      have he := (measurable_confinementEvent_and_shift U hU 0 (((k - 1) / 2 : ℕ) : ℝ)).2 (row k l) ω
      simp only [zero_add] at he
      have ht := he.2 (by simpa only [shift_iterate] using hl)
      convert ht using 1
      funext z
      rw [zero_add]
    have hofflow (l : ℕ)
        (hl : ∀ᶠ z in toContact {u : Plane | -u ∈ U}, ∀ p : grid.Walk (0 : ℤ × ℤ) z, p.IsPath →
          IsGeodesic ((Shape.shift ((k : ℤ), 0))^[l] ω) p →
          ∀ w ∈ p.support, (0 : ℤ × ℤ).2 ≤ w.2 →
            ‖toPlane (w - (0 : ℤ × ℤ))‖ ≤ (((k - 1) / 2 : ℕ) : ℝ)) :
        ∀ᶠ z in toContact {u : Plane | -u ∈ U}, ∀ p : grid.Walk (row k l) z, p.IsPath → IsGeodesic ω p →
          ∀ w ∈ p.support, (row k l).2 ≤ w.2 →
            ‖toPlane (w - row k l)‖ ≤ (((k - 1) / 2 : ℕ) : ℝ) := by
      have he := (measurable_confinementEventLower_and_shift {u : Plane | -u ∈ U} hU.neg 0
        (((k - 1) / 2 : ℕ) : ℝ)).2 (row k l) ω
      simp only [zero_add] at he
      have ht := he.2 (by simpa only [shift_iterate] using hl)
      convert ht using 1
      funext z
      rw [zero_add]
    let q : ℤ → ℤ × ℤ := fun n => qs ((Shape.shift ((k : ℤ), 0))^[i] ω) n + row k i
    have hq' : IsBigeodesic ω q := by
      apply (Bigeo.Part1.isBigeodesic_envAct_iff ω (row k i) _).1
      simpa only [shift_iterate] using hq
    have hqi' : Function.Injective q := fun a b hab => hqi (add_right_cancel hab)
    have hq0' : q 0 = row k i := by simp only [q, hq0, zero_add]
    have hescp : Tendsto (fun n : ℕ => qs ((Shape.shift ((k : ℤ), 0))^[i] ω) n) atTop cofinite := by
      rw [← Nat.cofinite_eq_atTop]
      exact (hqi.comp Nat.cast_injective).tendsto_cofinite
    have hescm : Tendsto (fun n : ℕ => qs ((Shape.shift ((k : ℤ), 0))^[i] ω) (-(n : ℤ))) atTop cofinite := by
      rw [← Nat.cofinite_eq_atTop]
      exact (hqi.comp (neg_injective.comp Nat.cast_injective)).tendsto_cofinite
    have hdp' : dir (fun n : ℕ => q n) ⊆ contactArc μ (φ (σ ((Shape.shift ((k : ℤ), 0))^[i] ω))) := by
      simpa only [q, Bigeo.Part1.dir_add_const hescp] using hdp
    have hdm' : dir (fun n : ℕ => q (-(n : ℤ))) ⊆ contactArc μ (-φ (σ ((Shape.shift ((k : ℤ), 0))^[i] ω))) := by
      simpa only [q, Bigeo.Part1.dir_add_const hescm] using hdm
    have hupper := hup U hU hU1 (φ α) (φ (σ ((Shape.shift ((k : ℤ), 0))^[i] ω)))
      hfa (hφs _ hsi).1 (hφs α hαI).2.2.2 (hφs _ hsi).2.2.2
      (hord α hαI _ hsi hsi1) (row k i) (row k j) ((k - 1) / 2) ((k - 1) / 2)
      rfl (row_gap k i j hk hij) (hoffup i hia) (hoffup j hja)
    have hlU : ∀ u ∈ {u : Plane | -u ∈ U}, ‖u‖ = 1 ∧ u 1 < 0 := by
      intro u hu
      have hv := hU1 (-u) hu
      simpa only [norm_neg, PiLp.neg_apply, neg_pos] using hv
    have hsub (s : ℝ) (hs : s ∈ Icc lo hi) :
        contactArc μ (-φ s) ⊆ {u : Plane | -u ∈ U} := fun u hu =>
      (hφs s hs).2.2.2 (contact_neg.1 hu)
    have hsep : ∀ u ∈ contactArc μ (-φ β),
        ∀ v ∈ contactArc μ (-φ (σ ((Shape.shift ((k : ℤ), 0))^[i] ω))),
        v 0 * u 1 < u 0 * v 1 := by
      intro u hu v hv
      have he := hord _ hsi β hβI hsi2 (-v) (contact_neg.1 hv) (-u) (contact_neg.1 hu)
      simpa only [PiLp.neg_apply, neg_mul_neg] using he
    have hlower := hlow _ hU.neg hlU (-φ β) (-φ (σ ((Shape.shift ((k : ℤ), 0))^[i] ω)))
      hfb (JointBorelFormTestAux.supporting_neg (hφs _ hsi).1) (hsub β hβI) (hsub _ hsi)
      hsep (row k i) (row k j) ((k - 1) / 2) ((k - 1) / 2)
      rfl (row_gap k i j hk hij) (hofflow i hib) (hofflow j hjb)
    have hbound := iInf_passExcess_le_neg_add_contactLimits ω μ q hqi' hq' _ hdp' hdm'
      (φ α) (-φ β) (row k j) (by simpa only [hq0'] using hupper)
      (by simpa only [hq0'] using hlower) (Pa ω) (Pb ω) (hPa ω) (hPb ω)
    have hdisp : ((((j - i : ℕ) : ℤ) * (k : ℤ), 0) : ℤ × ℤ) + row k i = row k j := by
      ext <;> simp [row, Nat.cast_sub hij.le, sub_mul]
    have he (n : ℕ) :
        passExcess ((Shape.shift ((k : ℤ), 0))^[i] ω) ((((j - i : ℕ) : ℤ) * (k : ℤ), 0))
          (qs ((Shape.shift ((k : ℤ), 0))^[i] ω) (-(n : ℤ)))
          (qs ((Shape.shift ((k : ℤ), 0))^[i] ω) n) =
        passExcess ω (row k j) (q (-(n : ℤ))) (q n) := by
      rw [shift_iterate]
      simp only [passExcess, Shape.passageTime_shift, hdisp, q, shift_iterate]
    simpa only [he, hq0', A] using hbound

end AhlbergHoffman.Ordinary
