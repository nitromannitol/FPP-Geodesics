/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.AssumptionA1
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Ordinary.Core.Law
public import AhlbergHoffman.Ordinary.Core.Terminal
public import AhlbergHoffman.Infra.Shape.Cylinder
public import AhlbergHoffman.Ordinary.Obligations.Contact.SummingLemma
public import AhlbergHoffman.Ordinary.Obligations.Contact.OffsetEvent
public import AhlbergHoffman.Ordinary.Obligations.Contact.WidthMeasurable
public import AhlbergHoffman.Ordinary.Obligations.Contact.ContactLimitLinear
public import AhlbergHoffman.Ordinary.Obligations.Contact.ExtremalContactLimits
public import AhlbergHoffman.Ordinary.Obligations.Contact.ExpectedWidthBoundAuxGeometry
public import AhlbergHoffman.Ordinary.Obligations.Contact.ExpectedWidthBoundAuxWidth

/-!
# The expected width on a marked grid: the application of the summing lemma

Source: Part I, Section 8.

On `Ω = Config` take `θ = shift (k, 0)`, the marked set `M` of the offset test at `x₀` with bound `(k - 1) / 2`,
`Z = 1_E W` with `E` the event that `x₀` and `x₀ + (k, 0)` are both marked and `W` the width at the middle contact,
and `A i j = (Q - P)(x_i, x_j)` for ordinary limits `P`, `Q` at the outer contacts. The ordering (8.2) bounds the
width by `A` and gives `A ≥ 0` between consecutive marks, and the asymptotic linearity (8.1) of `P`, `Q` bounds the
chords of `A`; the summing lemma (8.3) gives `E Z ≤ k (ft e₁ - fs e₁)`.
-/

@[expose] public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary.ExpectedWidthBoundAux

/-- **The expected width on a marked grid** (Part I, Section 8), the statement of `lintegral_width_le_of_marked`, proved here. -/
theorem lintegral_width_le (P : Measure Config) [IsProbabilityMeasure P] (hP : BroaderLaw P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (U : Set Plane) (hU : IsCompact U)
    (hU1 : ∀ u ∈ U, ‖u‖ = 1 ∧ 0 < u 1) (fs fr ft : Plane →L[ℝ] ℝ)
    (hs : IsSupporting μ fs) (hr : IsSupporting μ fr) (ht : IsSupporting μ ft)
    (hsU : contactArc μ fs ⊆ U) (hrU : contactArc μ fr ⊆ U) (htU : contactArc μ ft ⊆ U)
    (hsr : ∀ u ∈ contactArc μ fs, ∀ v ∈ contactArc μ fr, u 0 * v 1 < v 0 * u 1)
    (hrt : ∀ u ∈ contactArc μ fr, ∀ v ∈ contactArc μ ft, u 0 * v 1 < v 0 * u 1)
    (hst : fs (!₂[1, 0]) ≤ ft (!₂[1, 0])) (x₀ : ℤ × ℤ) (k : ℕ) (hk : 0 < k) :
    ∫⁻ ω in {ω : Config | (∀ᶠ z in toContact U, ∀ p : grid.Walk x₀ z, p.IsPath → IsGeodesic ω p →
        ∀ w ∈ p.support, w.2 ≤ x₀.2 → ‖toPlane (w - x₀)‖ ≤ (((k - 1) / 2 : ℕ) : ℝ)) ∧
      (∀ᶠ z in toContact U, ∀ p : grid.Walk (x₀ + ((k : ℤ), 0)) z, p.IsPath → IsGeodesic ω p →
        ∀ w ∈ p.support, w.2 ≤ (x₀ + ((k : ℤ), 0)).2 → ‖toPlane (w - (x₀ + ((k : ℤ), 0)))‖ ≤ (((k - 1) / 2 : ℕ) : ℝ))},
      ENNReal.ofReal
        (Filter.limsup (fun z : ℤ × ℤ => (passageTime ω x₀ z : ℝ) - passageTime ω (x₀ + ((k : ℤ), 0)) z)
            (toContact (contactArc μ fr)) -
          Filter.liminf (fun z : ℤ × ℤ => (passageTime ω x₀ z : ℝ) - passageTime ω (x₀ + ((k : ℤ), 0)) z)
            (toContact (contactArc μ fr))) ∂P ≤
      ENNReal.ofReal ((k : ℝ) * (ft (!₂[1, 0]) - fs (!₂[1, 0]))) := by
  classical
  obtain ⟨F, hF, hiid⟩ := hP.exists_isIIDWeights
  have := hF
  -- the contact arcs
  have hKs_c : IsCompact (contactArc μ fs) := isCompact_contactArc μ fs
  have hKr_c : IsCompact (contactArc μ fr) := isCompact_contactArc μ fr
  have hKt_c : IsCompact (contactArc μ ft) := isCompact_contactArc μ ft
  have hKs_ne : (contactArc μ fs).Nonempty := contactArc_nonempty μ fs hs
  have hKr_ne : (contactArc μ fr).Nonempty := contactArc_nonempty μ fr hr
  have hKt_ne : (contactArc μ ft).Nonempty := contactArc_nonempty μ ft ht
  have hKs1 : ∀ u ∈ contactArc μ fs, ‖u‖ = 1 := fun u hu => hu.1
  have hKr1 : ∀ u ∈ contactArc μ fr, ‖u‖ = 1 := fun u hu => hu.1
  have hKt1 : ∀ u ∈ contactArc μ ft, ‖u‖ = 1 := fun u hu => hu.1
  have hst' : ∀ u ∈ contactArc μ fs, ∀ v ∈ contactArc μ ft, u 0 * v 1 < v 0 * u 1 :=
    arc_order_trans hKr_ne (fun u hu => (hU1 u (hsU hu)).2) (fun u hu => (hU1 u (hrU hu)).2)
      (fun u hu => (hU1 u (htU hu)).2) hsr hrt
  -- ordinary limits at the outer contacts
  have hPex : ∀ ω : Config, ∃ Pl : ℤ × ℤ → ℤ × ℤ → ℝ, IsContactLimit ω (contactArc μ fs) Pl := fun ω =>
    (exists_isContactLimit_eq_limsup_and_liminf ω _ hKs_c hKs_ne hKs1 0 0).1.imp fun _ h => h.1
  have hQex : ∀ ω : Config, ∃ Pl : ℤ × ℤ → ℤ × ℤ → ℝ, IsContactLimit ω (contactArc μ ft) Pl := fun ω =>
    (exists_isContactLimit_eq_limsup_and_liminf ω _ hKt_c hKt_ne hKt1 0 0).1.imp fun _ h => h.1
  choose Pp hPp using hPex
  choose Qp hQp using hQex
  -- the events and the width
  set h : ℝ := (((k - 1) / 2 : ℕ) : ℝ) with hh
  have hM : MeasurableSet (conf U h x₀) := (measurable_confinementEvent_and_shift U hU x₀ h).1
  have hM1 : MeasurableSet (conf U h (x₀ + ((k : ℤ), 0))) :=
    (measurable_confinementEvent_and_shift U hU (x₀ + ((k : ℤ), 0)) h).1
  have hE : MeasurableSet (conf U h x₀ ∩ conf U h (x₀ + ((k : ℤ), 0))) := hM.inter hM1
  set W : Config → ℝ := fun ω =>
    Filter.limsup (fun z : ℤ × ℤ => (passageTime ω x₀ z : ℝ) - passageTime ω (x₀ + ((k : ℤ), 0)) z)
        (toContact (contactArc μ fr)) -
      Filter.liminf (fun z : ℤ × ℤ => (passageTime ω x₀ z : ℝ) - passageTime ω (x₀ + ((k : ℤ), 0)) z)
        (toContact (contactArc μ fr)) with hW
  have hWmeas : Measurable W := by
    obtain ⟨h1, h2, -⟩ := measurable_limsup_sub_and_shift (contactArc μ fr) hKr_c x₀ (x₀ + ((k : ℤ), 0))
    exact h1.sub h2
  have hW0 : ∀ ω, 0 ≤ W ω := fun ω => width_nonneg ω _ hKr_c hKr_ne hKr1 _ _
  set E : Set Config := conf U h x₀ ∩ conf U h (x₀ + ((k : ℤ), 0)) with hEdef
  set Z : Config → ℝ := E.indicator W with hZdef
  have hZ : Measurable Z := hWmeas.indicator hE
  have hZ0 : ∀ ω, 0 ≤ Z ω := fun ω => Set.indicator_nonneg (fun ω _ => hW0 ω) ω
  have hZM : ∀ ω, ω ∉ conf U h x₀ → Z ω = 0 := fun ω hω =>
    Set.indicator_of_notMem (fun hmem => hω hmem.1) _
  -- the shift and its iterates on the marks
  have hθ : MeasurePreserving (Shape.shift ((k : ℤ), 0)) P P := Shape.measurePreserving_shift hiid _
  have hconf : ∀ (a : ℤ × ℤ) (i : ℕ) (ω : Config),
      (Shape.shift ((k : ℤ), 0))^[i] ω ∈ conf U h a ↔ ω ∈ conf U h (a + (((i : ℤ) * k), 0)) := by
    intro a i ω
    rw [iterate_shift]
    exact ((measurable_confinementEvent_and_shift U hU a h).2 (((i : ℤ) * k), 0) ω).symm
  -- the additive functions
  set A : Config → ℕ → ℕ → ℝ := fun ω i j =>
    Qp ω (site x₀ k i) (site x₀ k j) - Pp ω (site x₀ k i) (site x₀ k j) with hAdef
  have hA : ∀ ω i j l, i ≤ j → j ≤ l → A ω i j + A ω j l = A ω i l := by
    intro ω i j l _ _
    have h1 := (hPp ω).add (site x₀ k i) (site x₀ k j) (site x₀ k l)
    have h2 := (hQp ω).add (site x₀ k i) (site x₀ k j) (site x₀ k l)
    simp only [hAdef]
    linarith
  set lam : ℝ := (k : ℝ) * (ft (!₂[1, 0]) - fs (!₂[1, 0])) with hlamdef
  have hlam : 0 ≤ lam := mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 hst)
  -- chords of `A` (8.1)
  have hlin : ∀ᵐ ω ∂P, ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ N i j : ℕ, i ≤ j → j ≤ N → A ω i j ≤ ((j - i : ℕ) : ℝ) * lam + N * ε N := by
    filter_upwards [ae_abs_contactLimit_sub_le P hP μ hμ] with ω hω
    have hLs := hω (contactArc μ fs) fs hKs_c
      (fun u hu => ⟨hu.1, hasFDerivAt_of_mem_contactArc P hP μ hμ fs hs hu⟩) (Pp ω) (hPp ω)
    have hLt := hω (contactArc μ ft) ft hKt_c
      (fun u hu => ⟨hu.1, hasFDerivAt_of_mem_contactArc P hP μ hμ ft ht hu⟩) (Qp ω) (hQp ω)
    have hself : A ω 0 0 = 0 := by
      simp only [hAdef]
      rw [(hPp ω).self, (hQp ω).self]
      norm_num
    obtain ⟨e, he, hbound⟩ := exists_seq_tendsto_zero
      (fun i j => A ω i j - ((j : ℝ) - i) * lam) (by simp [hself]) (by
        intro ε hε
        have hε2 : 0 < ε / 2 := by positivity
        filter_upwards [hLs (Shape.supNorm x₀ + k) (ε / 2) hε2, hLt (Shape.supNorm x₀ + k) (ε / 2) hε2,
          eventually_ge_atTop 1] with N h1 h2 hN i j hij hjN
        have hbox : ∀ m : ℕ, m ≤ N → Shape.supNorm (site x₀ k m) ≤ (Shape.supNorm x₀ + k) * N := by
          intro m hm
          refine (supNorm_site_le x₀ k m).trans ?_
          have : m * k ≤ N * k := Nat.mul_le_mul_right _ hm
          have h3 : Shape.supNorm x₀ ≤ Shape.supNorm x₀ * N := Nat.le_mul_of_pos_right _ hN
          nlinarith
        have hP1 := h1 (site x₀ k i) (site x₀ k j) (hbox i (hij.trans hjN)) (hbox j hjN)
        have hQ1 := h2 (site x₀ k i) (site x₀ k j) (hbox i (hij.trans hjN)) (hbox j hjN)
        rw [toPlane_site_sub, map_smul, smul_eq_mul, abs_le] at hP1 hQ1
        simp only [hAdef]
        have : ((j : ℝ) - i) * lam = (((j : ℝ) - i) * k) * ft (!₂[1, 0]) - (((j : ℝ) - i) * k) * fs (!₂[1, 0]) := by
          simp only [hlamdef]
          ring
        rw [this]
        linarith [hP1.1, hP1.2, hQ1.1, hQ1.2])
    refine ⟨e, he, fun N i j hij hjN => ?_⟩
    have := hbound N i j hij hjN
    rw [Nat.cast_sub hij]
    linarith
  -- consecutive marks (8.2)
  have hmark : ∀ᵐ ω ∂P, ∀ i j : ℕ, i < j → (Shape.shift ((k : ℤ), 0))^[i] ω ∈ conf U h x₀ →
      (Shape.shift ((k : ℤ), 0))^[j] ω ∈ conf U h x₀ →
      (∀ m, i < m → m < j → (Shape.shift ((k : ℤ), 0))^[m] ω ∉ conf U h x₀) →
      Z ((Shape.shift ((k : ℤ), 0))^[i] ω) ≤ A ω i j := by
    filter_upwards [ae_orderAt P hP μ hμ U hU hU1 fs fr hs hr hsU hrU hsr,
      ae_orderAt P hP μ hμ U hU hU1 fr ft hr ht hrU htU hrt,
      ae_orderAt P hP μ hμ U hU hU1 fs ft hs ht hsU htU hst'] with ω hOsr hOrt hOst
    intro i j hij hi hj hbetween
    have hi' : ω ∈ conf U h (site x₀ k i) := (hconf x₀ i ω).1 hi
    have hj' : ω ∈ conf U h (site x₀ k j) := (hconf x₀ j ω).1 hj
    have hsep : (site x₀ k i).1 + (((k - 1) / 2 : ℕ) : ℤ) + (((k - 1) / 2 : ℕ) : ℤ) < (site x₀ k j).1 := by
      rw [site_fst, site_fst]
      have hd : (i : ℤ) * k + k ≤ (j : ℤ) * k := by
        have : (1 : ℤ) ≤ (j : ℤ) - i := by omega
        nlinarith
      omega
    have hA0 : 0 ≤ A ω i j := by
      have := hOst (site x₀ k i) (site x₀ k j) _ _ (by rw [site_snd, site_snd]) hsep hi' hj' (Pp ω) (Qp ω)
        (hPp ω) (hQp ω)
      simp only [hAdef]
      linarith
    by_cases hZi : (Shape.shift ((k : ℤ), 0))^[i] ω ∈ E
    · have hi1 := hZi.2
      have hi1' : ω ∈ conf U h (site x₀ k (i + 1)) := by
        have := (hconf (x₀ + ((k : ℤ), 0)) i ω).1 hi1
        rwa [site_add_shift] at this
      have hji : j = i + 1 := by
        by_contra hne
        refine hbetween (i + 1) (Nat.lt_succ_self i) (by omega) ?_
        exact (hconf x₀ (i + 1) ω).2 hi1'
      subst hji
      rw [hZdef, Set.indicator_of_mem hZi]
      show W ((Shape.shift ((k : ℤ), 0))^[i] ω) ≤ A ω i (i + 1)
      rw [iterate_shift]
      obtain ⟨-, -, hshift⟩ := measurable_limsup_sub_and_shift (contactArc μ fr) hKr_c x₀ (x₀ + ((k : ℤ), 0))
      obtain ⟨hs1, hs2⟩ := hshift (((i : ℤ) * k), 0) ω
      have hx : x₀ + (((i : ℤ) * k), 0) = site x₀ k i := rfl
      have hy : x₀ + ((k : ℤ), 0) + (((i : ℤ) * k), 0) = site x₀ k (i + 1) := site_add_shift x₀ k i
      simp only [hW]
      rw [hs1, hs2, hx, hy]
      exact width_le ω U _ _ _ hKr_c hKr_ne hKr1 hOsr hOrt (site x₀ k i) (site x₀ k (i + 1)) _ _
        (by rw [site_snd, site_snd]) hsep hi' hi1' (Pp ω) (Qp ω) (hPp ω) (hQp ω)
    · rw [hZdef, Set.indicator_of_notMem hZi]
      exact hA0
  have key := lintegral_ofReal_le_of_summing P (Shape.shift ((k : ℤ), 0)) hθ (conf U h x₀) hM Z hZ hZ0 hZM A hA
    lam hlam hlin hmark
  have heq : ∫⁻ ω, ENNReal.ofReal (Z ω) ∂P = ∫⁻ ω in E, ENNReal.ofReal (W ω) ∂P := by
    rw [← lintegral_indicator hE]
    congr 1
    funext ω
    by_cases hω : ω ∈ E <;> simp [hZdef, Set.indicator, hω]
  rw [heq] at key
  exact key

end AhlbergHoffman.Ordinary.ExpectedWidthBoundAux
