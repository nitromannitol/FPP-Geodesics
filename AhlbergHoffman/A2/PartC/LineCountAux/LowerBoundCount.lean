/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.LineCountAux
public import AhlbergHoffman.A2.PartC.LineCountAux.LowerBoundMoment
public import Mathlib.MeasureTheory.MeasurableSpace.NCard

/-!
# Tail bounds for line visits under a positive edge lower bound

This module gives the normalized second-moment tail estimate and the pathwise count comparison used
in the line-intersection corollary.
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.A2.PartC

private theorem lowerBound_walkCost_ge_length {a : ℝ≥0} (ω : Config) {u v : ℤ × ℤ}
    (p : grid.Walk u v) (hlow : ∀ e : Edge, a ≤ ω e) :
    a * (p.length : ℝ≥0) ≤ walkCost ω p := by
  induction p with
  | nil => simp [AhlbergHoffman.Shape.walkCost_nil]
  | @cons x y z h q ih =>
      rw [AhlbergHoffman.Shape.walkCost_cons, SimpleGraph.Walk.length_cons]
      have he : a ≤ ω ⟨s(x, y), h⟩ := hlow ⟨s(x, y), h⟩
      simp only [Nat.cast_add, Nat.cast_one]
      calc
        a * (↑q.length + 1) = a * ↑q.length + a := by ring
        _ ≤ walkCost ω q + ω ⟨s(x, y), h⟩ := add_le_add ih he
        _ = ω ⟨s(x, y), h⟩ + walkCost ω q := by ac_rfl

private theorem lowerBound_abs_coord_walk {u v : ℤ × ℤ} (p : grid.Walk u v) :
    ∀ z ∈ p.support,
      |z.1 - u.1| ≤ (p.length : ℤ) ∧ |z.2 - u.2| ≤ (p.length : ℤ) := by
  induction p with
  | nil =>
      intro z hz
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
      subst z
      simp
  | @cons x y z h q ih =>
      intro w hw
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
      rcases hw with rfl | hw
      · simp only [sub_self, abs_zero]
        constructor <;> omega
      · have hi := ih w hw
        have hadj := AhlbergHoffman.Shape.grid_adj_iff.mp h
        have hstep₁ : |y.1 - x.1| ≤ 1 := by
          rw [abs_le]
          rcases hadj with hxy | hxy | hxy | hxy <;> omega
        have hstep₂ : |y.2 - x.2| ≤ 1 := by
          rw [abs_le]
          rcases hadj with hxy | hxy | hxy | hxy <;> omega
        constructor
        · calc
            |w.1 - x.1| = |(w.1 - y.1) + (y.1 - x.1)| := by congr 1; omega
            _ ≤ |w.1 - y.1| + |y.1 - x.1| := abs_add_le _ _
            _ ≤ (q.length : ℤ) + 1 := add_le_add hi.1 hstep₁
            _ = ((SimpleGraph.Walk.cons h q).length : ℤ) := by simp
        · calc
            |w.2 - x.2| = |(w.2 - y.2) + (y.2 - x.2)| := by congr 1; omega
            _ ≤ |w.2 - y.2| + |y.2 - x.2| := abs_add_le _ _
            _ ≤ (q.length : ℤ) + 1 := add_le_add hi.2 hstep₂
            _ = ((SimpleGraph.Walk.cons h q).length : ℤ) := by simp

private def lowerBound_walkSupportSet {u v : ℤ × ℤ} (p : grid.Walk u v) :
    Set (ℤ × ℤ) := {z | z ∈ p.support}

private theorem lowerBound_walkSupport_encard {u v : ℤ × ℤ} (p : grid.Walk u v)
    (hp : p.IsPath) :
    (lowerBound_walkSupportSet p).encard = (p.length + 1 : ℕ∞) := by
  have hset : lowerBound_walkSupportSet p = (p.support.toFinset : Set (ℤ × ℤ)) := by
    ext z
    simp [lowerBound_walkSupportSet]
  rw [hset, Set.encard_coe_eq_coe_finsetCard,
    List.toFinset_card_of_nodup hp.support_nodup, SimpleGraph.Walk.length_support]
  simp

noncomputable def lowerBound_moment_constant (P : Measure Config) : ℝ≥0∞ :=
  4 * (∫⁻ ω, (AhlbergHoffman.Shape.hCost ω 0 : ℝ≥0∞) ^ 2 ∂P +
    ∫⁻ ω, (AhlbergHoffman.Shape.vCost ω 0 : ℝ≥0∞) ^ 2 ∂P)

theorem lowerBound_moment_constant_lt_top (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) : lowerBound_moment_constant P < ∞ := by
  have hH := lowerBound_lintegral_sq_hCost_lt_top hP.moment
  have hV := lowerBound_lintegral_sq_vCost_lt_top hP.moment
  dsimp [lowerBound_moment_constant]
  exact ENNReal.mul_lt_top (by norm_num) (ENNReal.add_lt_top.mpr ⟨hH, hV⟩)

theorem lowerBound_normalized_passageTime_moment (P : Measure Config)
    [IsProbabilityMeasure P] (hP : AssumptionA2 P) (v : ℤ × ℤ)
    (hr : 1 ≤ ‖toPlane v‖) :
    ∫⁻ ω, ((passageTime ω 0 v : ℝ≥0∞) / ENNReal.ofReal ‖toPlane v‖) ^ 2 ∂P ≤
      lowerBound_moment_constant P := by
  let r := ENNReal.ofReal ‖toPlane v‖
  let T : Config → ℝ≥0∞ := fun ω => passageTime ω 0 v
  have hr1 : 1 ≤ r := by
    dsimp [r]
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hr
  have hr0 : r ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hr1)
  have hrTop : r ≠ ∞ := ENNReal.ofReal_ne_top
  have hTmeas : Measurable T := (AhlbergHoffman.Shape.measurable_passageTime 0 v).coe_nnreal_ennreal
  have hscaled :
      ∫⁻ ω, (T ω / r) ^ 2 ∂P = (r⁻¹) ^ 2 * ∫⁻ ω, (T ω) ^ 2 ∂P := by
    have hfun : (fun ω => (T ω / r) ^ 2) = fun ω => (r⁻¹) ^ 2 * (T ω) ^ 2 := by
      funext ω
      simp only [div_eq_mul_inv, mul_pow]
      ac_rfl
    rw [hfun, lintegral_const_mul _ (hTmeas.pow_const 2)]
  have hT2 := lowerBound_lintegral_sq_passageTime_le P hP v
  have hT2' : ∫⁻ ω, (T ω) ^ 2 ∂P ≤ lowerBound_moment_constant P * r ^ 2 := by
    simpa [T, r, lowerBound_moment_constant] using hT2
  calc
    ∫⁻ ω, (T ω / r) ^ 2 ∂P = (r⁻¹) ^ 2 * ∫⁻ ω, (T ω) ^ 2 ∂P := hscaled
    _ ≤ (r⁻¹) ^ 2 * (lowerBound_moment_constant P * r ^ 2) := by
      simpa [mul_comm] using _root_.mul_le_mul_left hT2' ((r⁻¹) ^ 2)
    _ = lowerBound_moment_constant P := by
      have hcancel : (r⁻¹) ^ 2 * r ^ 2 = 1 := by
        rw [← mul_pow, ENNReal.inv_mul_cancel hr0 hrTop, one_pow]
      calc
        (r⁻¹) ^ 2 * (lowerBound_moment_constant P * r ^ 2) =
            ((r⁻¹) ^ 2 * r ^ 2) * lowerBound_moment_constant P := by ac_rfl
        _ = lowerBound_moment_constant P := by rw [hcancel, one_mul]

def lowerBound_lineSet (v : ℤ × ℤ) (ω : Config) : Set (ℤ × ℤ) :=
  {z | ω ∈ geoVertexEvent z 0 v ∧ ∃ t : ℝ, toPlane z = t • toPlane v}

def lowerBound_lineWindowSet (M : ℝ) (v : ℤ × ℤ) (ω : Config) : Set (ℤ × ℤ) :=
  {z | ω ∈ geoVertexEvent z 0 v ∧ (∃ t : ℝ, toPlane z = t • toPlane v) ∧
    |(z.1 : ℝ)| ≤ M * ‖toPlane v‖ ∧ |(z.2 : ℝ)| ≤ M * ‖toPlane v‖}

theorem measurable_lowerBound_lineWindow_count (M : ℝ) (hM : 0 ≤ M)
    (v : ℤ × ℤ) :
    Measurable (fun ω => (((lowerBound_lineWindowSet M v ω).encard : ℕ∞) : ℝ≥0∞)) := by
  classical
  let F := lineWindowFinset M v
  have hset (ω : Config) :
      lowerBound_lineWindowSet M v ω =
        {z : ℤ × ℤ | ω ∈ geoVertexEvent z 0 v ∧ z ∈ F} := by
    ext z
    simp [lowerBound_lineWindowSet, F, lineWindowFinset_mem hM]
  have hcount (ω : Config) :
      (((lowerBound_lineWindowSet M v ω).encard : ℕ∞) : ℝ≥0∞) =
        ∑ z ∈ F, (geoVertexEvent z 0 v).indicator (fun _ => (1 : ℝ≥0∞)) ω := by
    have hfilter :
        {z : ℤ × ℤ | ω ∈ geoVertexEvent z 0 v ∧ z ∈ F} =
          (F.filter fun z => ω ∈ geoVertexEvent z 0 v : Finset (ℤ × ℤ)) := by
      ext z
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter]
      exact and_comm
    rw [hset ω, hfilter, Set.encard_coe_eq_coe_finsetCard]
    calc
      ((F.filter fun z => ω ∈ geoVertexEvent z 0 v).card : ℝ≥0∞) =
          ∑ z ∈ F.filter (fun z => ω ∈ geoVertexEvent z 0 v), (1 : ℝ≥0∞) := by simp
      _ = ∑ z ∈ F, if ω ∈ geoVertexEvent z 0 v then 1 else 0 := by
        rw [Finset.sum_filter]
      _ = ∑ z ∈ F, (geoVertexEvent z 0 v).indicator (fun _ => (1 : ℝ≥0∞)) ω := by
        simp [Set.indicator]
  have hfun : (fun ω => ((lowerBound_lineWindowSet M v ω).encard : ℝ≥0∞)) =
      fun ω => ∑ z ∈ F, (geoVertexEvent z 0 v).indicator (fun _ => (1 : ℝ≥0∞)) ω := by
    funext ω
    exact hcount ω
  rw [hfun]
  exact Finset.measurable_sum F fun z hz =>
    measurable_const.indicator (measurableSet_geoVertexEvent z 0 v)

/-- For a metric configuration with a positive lower bound on every edge, line visits outside a
linear window contribute only on the large-passage-time event. The estimate is already normalized
by the endpoint norm. -/
theorem lowerBound_line_count_pointwise {ω : Config} (hmetric : IsMetricConfig ω)
    (a₀ : ℝ) (ha₀ : 0 < a₀) (hlow : ∀ e : Edge, a₀ ≤ (ω e : ℝ))
    (M : ℝ) (hM : 1 ≤ M) (v : ℤ × ℤ) (hr : 1 ≤ ‖toPlane v‖) :
    ((lowerBound_lineSet v ω).encard : ℝ≥0∞) / ENNReal.ofReal ‖toPlane v‖ ≤
      ((lowerBound_lineWindowSet M v ω).encard : ℝ≥0∞) / ENNReal.ofReal ‖toPlane v‖ +
        (((passageTime ω 0 v : ℝ≥0∞) / ENNReal.ofReal ‖toPlane v‖) /
          ENNReal.ofReal a₀ + 1) *
          ({ω' | ENNReal.ofReal (a₀ * M) ≤
            (passageTime ω' 0 v : ℝ≥0∞) / ENNReal.ofReal ‖toPlane v‖}.indicator
              (fun _ => (1 : ℝ≥0∞)) ω) := by
  classical
  let r := ENNReal.ofReal ‖toPlane v‖
  let a := ENNReal.ofReal a₀
  let m := ENNReal.ofReal M
  let X : Config → ℝ≥0∞ := fun ω' => passageTime ω' 0 v / r
  have hr1 : 1 ≤ r := by
    dsimp [r]
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hr
  have hr0 : r ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hr1)
  have hrTop : r ≠ ∞ := ENNReal.ofReal_ne_top
  have ha0E : a ≠ 0 := by
    dsimp [a]
    exact (ENNReal.ofReal_pos.2 ha₀).ne'
  have haTop : a ≠ ∞ := ENNReal.ofReal_ne_top
  have hm1 : 1 ≤ m := by
    dsimp [m]
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hM
  have htailThreshold : a * m * r = ENNReal.ofReal (a₀ * M * ‖toPlane v‖) := by
    dsimp [a, m, r]
    calc
      ENNReal.ofReal a₀ * ENNReal.ofReal M * ENNReal.ofReal ‖toPlane v‖ =
          ENNReal.ofReal (a₀ * M) * ENNReal.ofReal ‖toPlane v‖ := by
            rw [ENNReal.ofReal_mul ha₀.le]
      _ = ENNReal.ofReal ((a₀ * M) * ‖toPlane v‖) :=
        (ENNReal.ofReal_mul (mul_nonneg ha₀.le (le_trans zero_le_one hM))).symm
      _ = ENNReal.ofReal (a₀ * M * ‖toPlane v‖) := by congr 1
  have hmetricGeo := hmetric.2.2 0 v
  obtain ⟨p, hp, huniq⟩ := hmetricGeo
  have hpPath : p.IsPath := Glue.isPath_of_isGeodesic hmetric.1 hp
  let aNN : ℝ≥0 := ⟨a₀, ha₀.le⟩
  have hlowNN : ∀ e : Edge, aNN ≤ ω e := by
    intro e
    exact_mod_cast hlow e
  have hcostNN := lowerBound_walkCost_ge_length ω p hlowNN
  have hcost : aNN * (p.length : ℝ≥0) ≤ passageTime ω 0 v := by
    exact hcostNN.trans_eq hp
  have hcostReal : a₀ * (p.length : ℝ) ≤ (passageTime ω 0 v : ℝ) := by
    exact_mod_cast hcost
  let O := lowerBound_lineSet v ω \ lowerBound_lineWindowSet M v ω
  have hOsub : O ⊆ lowerBound_walkSupportSet p := by
    intro z hz
    rcases hz with ⟨hzG, hznotW⟩
    rcases hzG.1 with ⟨q, hq, hzmem⟩
    have hqp : q = p := huniq q hq
    simpa [lowerBound_walkSupportSet, hqp] using hzmem
  have hOtail : ∀ z ∈ O, a * m ≤ X ω := by
    intro z hz
    rcases hz with ⟨hzG, hznotW⟩
    rcases hzG with ⟨⟨q, hq, hzmem⟩, hline⟩
    have hqp : q = p := huniq q hq
    subst q
    have hGeo : ω ∈ geoVertexEvent z 0 v := by
      exact ⟨p, hp, hzmem⟩
    have hout : ¬ |(z.1 : ℝ)| ≤ M * ‖toPlane v‖ ∨
        ¬ |(z.2 : ℝ)| ≤ M * ‖toPlane v‖ := by
      by_cases hx : |(z.1 : ℝ)| ≤ M * ‖toPlane v‖
      · by_cases hy : |(z.2 : ℝ)| ≤ M * ‖toPlane v‖
        · exact False.elim (hznotW ⟨hGeo, hline, hx, hy⟩)
        · exact Or.inr hy
      · exact Or.inl hx
    have hlenReal : M * ‖toPlane v‖ ≤ (p.length : ℝ) := by
      rcases hout with hx | hy
      · have hx' : M * ‖toPlane v‖ < |(z.1 : ℝ)| := lt_of_not_ge hx
        have hzcoord := (lowerBound_abs_coord_walk p z hzmem).1
        have hzcoord' : |(z.1 : ℝ)| ≤ (p.length : ℝ) := by
          exact_mod_cast (by simpa using hzcoord)
        linarith
      · have hy' : M * ‖toPlane v‖ < |(z.2 : ℝ)| := lt_of_not_ge hy
        have hzcoord := (lowerBound_abs_coord_walk p z hzmem).2
        have hzcoord' : |(z.2 : ℝ)| ≤ (p.length : ℝ) := by
          exact_mod_cast (by simpa using hzcoord)
        linarith
    have htailReal : a₀ * M * ‖toPlane v‖ ≤ (passageTime ω 0 v : ℝ) := by
      nlinarith [ha₀, hcostReal, hlenReal]
    have htailE : a * m * r ≤ (passageTime ω 0 v : ℝ≥0∞) := by
      rw [htailThreshold]
      simpa using ENNReal.ofReal_le_ofReal htailReal
    rw [ENNReal.le_div_iff_mul_le (Or.inl hr0) (Or.inl hrTop)]
    simpa [mul_assoc] using htailE
  have hOcount : O.encard ≤ (p.length + 1 : ℕ∞) := by
    calc
      O.encard ≤ (lowerBound_walkSupportSet p).encard := Set.encard_mono hOsub
      _ = (p.length + 1 : ℕ∞) := lowerBound_walkSupport_encard p hpPath
  have hOcountE : (O.encard : ℝ≥0∞) ≤ (p.length : ℝ≥0∞) + 1 := by
    exact_mod_cast hOcount
  have hcostE : a * (p.length : ℝ≥0∞) ≤ (passageTime ω 0 v : ℝ≥0∞) := by
    have hcast : (aNN : ℝ≥0∞) * (p.length : ℝ≥0∞) ≤
        (passageTime ω 0 v : ℝ≥0∞) := by exact_mod_cast hcost
    have haEq : (aNN : ℝ≥0∞) = a := by
      change (aNN : ℝ≥0∞) = ENNReal.ofReal a₀
      rw [ENNReal.coe_nnreal_eq]
      rfl
    rw [← haEq]
    exact hcast
  have hlenE : (p.length : ℝ≥0∞) ≤
      (passageTime ω 0 v : ℝ≥0∞) / a :=
    (ENNReal.le_div_iff_mul_le (Or.inl ha0E) (Or.inl haTop)).2 (by
      simpa [mul_comm] using hcostE)
  have hinvR : 1 / r ≤ 1 := by
    apply (ENNReal.div_le_iff hr0 hrTop).2
    simpa using hr1
  have hnormTail :
      (((passageTime ω 0 v : ℝ≥0∞) / a + 1) / r) ≤ X ω / a + 1 := by
    have hdiv : ((passageTime ω 0 v : ℝ≥0∞) / a) / r =
        ((passageTime ω 0 v : ℝ≥0∞) / r) / a := by
      simp only [div_eq_mul_inv]
      ac_rfl
    calc
      ((passageTime ω 0 v : ℝ≥0∞) / a + 1) / r =
          (((passageTime ω 0 v : ℝ≥0∞) / r) / a) + 1 / r := by
            rw [ENNReal.add_div, hdiv]
      _ ≤ X ω / a + 1 := by
        simpa [add_comm] using add_le_add_right hinvR (X ω / a)
  have hsplitE : ((lowerBound_lineSet v ω).encard : ℝ≥0∞) ≤
      (O.encard : ℝ≥0∞) + (lowerBound_lineWindowSet M v ω).encard := by
    exact_mod_cast
      (Set.encard_le_encard_sdiff_add_encard (lowerBound_lineSet v ω)
        (lowerBound_lineWindowSet M v ω))
  have hlevel : ENNReal.ofReal (a₀ * M) * r = a * m * r := by
    dsimp [a, m, r]
    rw [← ENNReal.ofReal_mul ha₀.le]
  have htailPred : (ENNReal.ofReal (a₀ * M) ≤ X ω) ↔ a * m ≤ X ω := by
    change ENNReal.ofReal (a₀ * M) ≤
        (passageTime ω 0 v : ℝ≥0∞) / r ↔ a * m ≤
          (passageTime ω 0 v : ℝ≥0∞) / r
    constructor
    · intro hc
      have hct : ENNReal.ofReal (a₀ * M) * r ≤
          (passageTime ω 0 v : ℝ≥0∞) :=
        (ENNReal.le_div_iff_mul_le (Or.inl hr0) (Or.inl hrTop)).1 hc
      have hat : a * m * r ≤ (passageTime ω 0 v : ℝ≥0∞) := by
        rw [← hlevel]
        exact hct
      exact (ENNReal.le_div_iff_mul_le (Or.inl hr0) (Or.inl hrTop)).2 hat
    · intro ha
      have hat : a * m * r ≤ (passageTime ω 0 v : ℝ≥0∞) :=
        (ENNReal.le_div_iff_mul_le (Or.inl hr0) (Or.inl hrTop)).1 ha
      have hct : ENNReal.ofReal (a₀ * M) * r ≤
          (passageTime ω 0 v : ℝ≥0∞) := by
        rw [hlevel]
        exact hat
      exact (ENNReal.le_div_iff_mul_le (Or.inl hr0) (Or.inl hrTop)).2 hct
  by_cases htail : a * m ≤ X ω
  · have hOscaled : (O.encard : ℝ≥0∞) / r ≤ X ω / a + 1 := by
      calc
        (O.encard : ℝ≥0∞) / r ≤ ((p.length : ℝ≥0∞) + 1) / r :=
            ENNReal.div_le_div_right hOcountE r
        _ ≤ ((passageTime ω 0 v : ℝ≥0∞) / a + 1) / r := by
          apply ENNReal.div_le_div_right
          exact add_le_add hlenE le_rfl
        _ ≤ X ω / a + 1 := hnormTail
    calc
      ((lowerBound_lineSet v ω).encard : ℝ≥0∞) / r ≤
          ((O.encard : ℝ≥0∞) + (lowerBound_lineWindowSet M v ω).encard) / r :=
            ENNReal.div_le_div_right hsplitE r
      _ = (O.encard : ℝ≥0∞) / r +
          (lowerBound_lineWindowSet M v ω).encard / r := by rw [ENNReal.add_div]
      _ ≤ (X ω / a + 1) +
          (lowerBound_lineWindowSet M v ω).encard / r := add_le_add hOscaled le_rfl
      _ = (lowerBound_lineWindowSet M v ω).encard / r + (X ω / a + 1) := by ac_rfl
      _ = _ := by
        have hIn : ω ∈ {ω' | ENNReal.ofReal (a₀ * M) ≤
            (passageTime ω' 0 v : ℝ≥0∞) / ENNReal.ofReal ‖toPlane v‖} := by
          change ENNReal.ofReal (a₀ * M) ≤ X ω
          exact htailPred.mpr htail
        rw [Set.indicator_of_mem hIn, mul_one]
  · have hOempty : O = ∅ := by
      ext z
      constructor
      · intro hz
        exact False.elim (htail (hOtail z hz))
      · simp
    have hGleW : ((lowerBound_lineSet v ω).encard : ℝ≥0∞) ≤
        (lowerBound_lineWindowSet M v ω).encard := by
      simpa [hOempty] using hsplitE
    calc
      ((lowerBound_lineSet v ω).encard : ℝ≥0∞) / r ≤
          (lowerBound_lineWindowSet M v ω).encard / r :=
            ENNReal.div_le_div_right hGleW r
      _ = _ := by
        have hnot : ¬ ω ∈ {ω' | ENNReal.ofReal (a₀ * M) ≤
            (passageTime ω' 0 v : ℝ≥0∞) / ENNReal.ofReal ‖toPlane v‖} := by
          intro h
          apply htail
          change ENNReal.ofReal (a₀ * M) ≤ X ω at h
          exact htailPred.mp h
        have hnotPred : ¬ ENNReal.ofReal (a₀ * M) ≤
            (passageTime ω 0 v : ℝ≥0∞) / ‖toPlane v‖ₑ := by
          intro h
          apply htail
          apply htailPred.mp
          simpa [X, r] using h
        simp [Set.indicator, hnotPred, r]

/-- The tail of a nonnegative random variable with a finite second moment is bounded by its
second moment divided by the threshold. -/
theorem lowerBound_lintegral_tail {P : Measure Config} {X : Config → ℝ≥0∞}
    (hX : Measurable X) {a c : ℝ≥0∞} (ha0 : a ≠ 0) (haTop : a ≠ ∞)
    (hc0 : c ≠ 0) (hcTop : c ≠ ∞) (hac : a ≤ c) :
    ∫⁻ ω, (X ω / a + 1) * ({ω | c ≤ X ω}.indicator (fun _ => (1 : ℝ≥0∞)) ω) ∂P ≤
      2 * ((∫⁻ ω, (X ω) ^ 2 ∂P) / (a * c)) := by
  let d := a * c
  have hd0 : d ≠ 0 := mul_ne_zero ha0 hc0
  have hdTop : d ≠ ∞ := ENNReal.mul_ne_top haTop hcTop
  have hdiv : ∫⁻ ω, (X ω) ^ 2 / d ∂P = (∫⁻ ω, (X ω) ^ 2 ∂P) / d := by
    have hfun : (fun ω => (X ω) ^ 2 / d) = fun ω => d⁻¹ * (X ω) ^ 2 := by
      funext ω
      simp [div_eq_mul_inv, mul_comm]
    rw [hfun, lintegral_const_mul _ (hX.pow_const 2)]
    simp [div_eq_mul_inv, mul_comm]
  calc
    ∫⁻ ω, (X ω / a + 1) * ({ω | c ≤ X ω}.indicator (fun _ => (1 : ℝ≥0∞)) ω) ∂P ≤
        ∫⁻ ω, 2 * ((X ω) ^ 2 / d) ∂P := by
          refine lintegral_mono fun ω => ?_
          by_cases hω : c ≤ X ω
          · have hXa : a ≤ X ω := hac.trans hω
            have hone : 1 ≤ X ω / a :=
              (ENNReal.le_div_iff_mul_le (Or.inl ha0) (Or.inl haTop)).2 (by simpa using hXa)
            have hXsq : X ω ≤ (X ω) ^ 2 / c := by
              apply (ENNReal.le_div_iff_mul_le (Or.inl hc0) (Or.inl hcTop)).2
              simpa [pow_two, mul_comm] using _root_.mul_le_mul_left hω (X ω)
            have hcancel : (X ω) ^ 2 / d * a = (X ω) ^ 2 / c := by
              dsimp [d]
              rw [ENNReal.div_mul _ (Or.inr ha0) (Or.inr haTop)]
              rw [show a * c / a = c by
                rw [mul_comm a c]
                exact ENNReal.mul_div_cancel_right ha0 haTop]
            have hratio : X ω / a ≤ (X ω) ^ 2 / d := by
              apply (ENNReal.div_le_iff ha0 haTop).2
              calc
                X ω ≤ (X ω) ^ 2 / c := hXsq
                _ = (X ω) ^ 2 / d * a := hcancel.symm
            have hsum : X ω / a + 1 ≤ 2 * ((X ω) ^ 2 / d) := by
              calc
                X ω / a + 1 ≤ X ω / a + X ω / a := by
                  simpa [add_comm] using add_le_add_left hone (X ω / a)
                _ = 2 * (X ω / a) := by rw [two_mul]
                _ ≤ 2 * ((X ω) ^ 2 / d) := by
                  simpa [mul_comm] using _root_.mul_le_mul_left hratio 2
            simpa [hω] using hsum
          · simp [hω]
    _ = 2 * ((∫⁻ ω, (X ω) ^ 2 ∂P) / d) := by
          rw [lintegral_const_mul _ ((hX.pow_const 2).div_const d), hdiv]

end AhlbergHoffman.A2.PartC
