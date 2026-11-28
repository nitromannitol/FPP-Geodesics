/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R418.Exist.MeanLimit
public import AhlbergHoffman.R418.Metric.PathEdges
public import AhlbergHoffman.Infra.WeakLimit
public import Mathlib.MeasureTheory.Group.LIntegral
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The existence proposition: the averaged laws

The joint state at parameter `t` is the point `Ξ t ω` of the countable
product `Xsp = ℝ^Idx` with coordinates the edge weights, the cocycle values
`b_t(x, y) = h_t(x) - h_t(y)` and the arrow codes. `lawN n` is its law when `t` is uniform on
`(0, n + 1]` and `ω ∼ P`. Translations act on `Xsp` by reindexing (`shiftX`), and
`shiftX z (Ξ t ω) = Ξ (t - ρ(z)) (envAct z ω)` (`shiftX_Ξ`), whence the total-variation bound
`lawN n (shiftX z ⁻¹' A) ≤ lawN n A + |ρ(z)| / (n + 1)` (`lawN_preimage_shiftX_le`; this gives
stationarity of the limit). Every coordinate is dominated by a fixed random variable of the
environment (`lawN_coord_compl_le`), giving tightness; the closed constraints hold at every level
(`lawN_eq_one_of_forall`); the arrow is absent with probability at most `|ρ(x)| / (n + 1)`
(`lawN_arrow_gt_le`); and `E b(0, z) = (n + 1)⁻¹ ∫₀ⁿ⁺¹ (f(t) - f(t - ρ(z))) dt`
(`integral_lawN_b`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.R418.Exist

/-- Coordinates: edge weights, cocycle values, arrow codes. -/
abbrev Idx : Type := Edge ⊕ ((ℤ × ℤ) × (ℤ × ℤ)) ⊕ (ℤ × ℤ)

/-- The state space of the stationary extension. -/
abbrev Xsp : Type := Idx → ℝ

/-- The coordinate of the weight of `e`. -/
def wIdx (e : Edge) : Idx := Sum.inl e

/-- The coordinate of the cocycle value `b(x, y)`. -/
def bIdx (x y : ℤ × ℤ) : Idx := Sum.inr (Sum.inl (x, y))

/-- The coordinate of the arrow at `x`. -/
def aIdx (x : ℤ × ℤ) : Idx := Sum.inr (Sum.inr x)

/-- Translation of indices. -/
def shiftIdx (z : ℤ × ℤ) : Idx → Idx
  | Sum.inl e => Sum.inl (Bridge.edgeShift z e)
  | Sum.inr (Sum.inl p) => Sum.inr (Sum.inl (p.1 + z, p.2 + z))
  | Sum.inr (Sum.inr x) => Sum.inr (Sum.inr (x + z))

/-- The lattice action on `Xsp`. -/
def shiftX (z : ℤ × ℤ) (ξ : Xsp) : Xsp := fun i => ξ (shiftIdx z i)

/-- The environment of a state. -/
noncomputable def envOf (ξ : Xsp) : Config := fun e => Real.toNNReal (ξ (wIdx e))

variable {ρ : Plane →L[ℝ] ℝ} {P : Measure Config} {μ : PlaneNorm}

variable (ρ) in
/-- The state at parameter `t`. -/
noncomputable def Ξ (t : ℝ) (ω : Config) : Xsp := fun i =>
  match i with
  | Sum.inl e => (ω e : ℝ)
  | Sum.inr (Sum.inl p) => hit ρ t ω p.1 - hit ρ t ω p.2
  | Sum.inr (Sum.inr x) => (arrowCode (ρ := ρ) t ω x : ℝ)

@[simp] theorem shiftX_wIdx (z : ℤ × ℤ) (ξ : Xsp) (e : Edge) :
    shiftX z ξ (wIdx e) = ξ (wIdx (Bridge.edgeShift z e)) := rfl

@[simp] theorem shiftX_bIdx (z : ℤ × ℤ) (ξ : Xsp) (x y : ℤ × ℤ) :
    shiftX z ξ (bIdx x y) = ξ (bIdx (x + z) (y + z)) := rfl

@[simp] theorem shiftX_aIdx (z : ℤ × ℤ) (ξ : Xsp) (x : ℤ × ℤ) :
    shiftX z ξ (aIdx x) = ξ (aIdx (x + z)) := rfl

@[simp] theorem Ξ_wIdx (t : ℝ) (ω : Config) (e : Edge) : Ξ ρ t ω (wIdx e) = ω e := rfl

@[simp] theorem Ξ_bIdx (t : ℝ) (ω : Config) (x y : ℤ × ℤ) :
    Ξ ρ t ω (bIdx x y) = hit ρ t ω x - hit ρ t ω y := rfl

@[simp] theorem Ξ_aIdx (t : ℝ) (ω : Config) (x : ℤ × ℤ) :
    Ξ ρ t ω (aIdx x) = arrowCode (ρ := ρ) t ω x := rfl

theorem shiftX_Ξ (t : ℝ) (z : ℤ × ℤ) (ω : Config) :
    shiftX z (Ξ ρ t ω) = Ξ ρ (t - ρ (toPlane z)) (envAct z ω) := by
  funext i
  rcases i with e | p | x
  · show (ω (Bridge.edgeShift z e) : ℝ) = (envAct z ω e : ℝ)
    rw [envAct, Shape.shift_apply_apply]
  · show hit ρ t ω (p.1 + z) - hit ρ t ω (p.2 + z) =
      hit ρ (t - ρ (toPlane z)) (envAct z ω) p.1 - hit ρ (t - ρ (toPlane z)) (envAct z ω) p.2
    rw [hit_envAct, hit_envAct, sub_add_cancel]
  · show (arrowCode (ρ := ρ) t ω (x + z) : ℝ) =
      arrowCode (ρ := ρ) (t - ρ (toPlane z)) (envAct z ω) x
    rw [arrowCode_envAct, sub_add_cancel]

theorem envOf_Ξ (t : ℝ) (ω : Config) : envOf (Ξ ρ t ω) = ω := by
  funext e
  simp [envOf]

theorem envOf_shiftX (z : ℤ × ℤ) (ξ : Xsp) : envOf (shiftX z ξ) = envAct z (envOf ξ) := by
  funext e
  rw [envAct, Shape.shift_apply_apply]
  rfl

theorem shiftX_zero (ξ : Xsp) : shiftX 0 ξ = ξ := by
  funext i
  rcases i with e | p | x
  · show ξ (wIdx (Bridge.edgeShift 0 e)) = ξ (wIdx e)
    rw [Bridge.edgeShift_zero]; rfl
  · show ξ (bIdx (p.1 + 0) (p.2 + 0)) = ξ (Sum.inr (Sum.inl p))
    simp [bIdx]
  · show ξ (aIdx (x + 0)) = ξ (aIdx x)
    simp

theorem shiftX_add (z w : ℤ × ℤ) (ξ : Xsp) : shiftX (z + w) ξ = shiftX z (shiftX w ξ) := by
  funext i
  rcases i with e | p | x
  · show ξ (wIdx (Bridge.edgeShift (z + w) e)) = ξ (wIdx (Bridge.edgeShift w (Bridge.edgeShift z e)))
    rw [add_comm, Bridge.edgeShift_add, Equiv.Perm.mul_apply]
  · show ξ (bIdx (p.1 + (z + w)) (p.2 + (z + w))) = ξ (bIdx (p.1 + z + w) (p.2 + z + w))
    simp [add_assoc]
  · show ξ (aIdx (x + (z + w))) = ξ (aIdx (x + z + w))
    simp [add_assoc]

theorem continuous_shiftX (z : ℤ × ℤ) : Continuous (shiftX z) :=
  continuous_pi fun _ => continuous_apply _

theorem continuous_envOf : Continuous envOf :=
  continuous_pi fun _ => continuous_real_toNNReal.comp (continuous_apply _)

theorem measurable_Ξ : Measurable fun p : ℝ × Config => Ξ ρ p.1 p.2 := by
  refine measurable_pi_iff.2 fun i => ?_
  rcases i with e | p | x
  · exact ((measurable_pi_apply e).comp measurable_snd).coe_nnreal_real
  · exact (measurable_hit p.1).sub (measurable_hit p.2)
  · exact Measurable.comp (g := fun n : ℕ => (n : ℝ)) measurable_from_top (measurable_arrowCode x)

/-! ### The uniform parameter -/

/-- The uniform law on `(0, L]`. -/
noncomputable def unif (L : ℝ) : Measure ℝ := (ENNReal.ofReal L)⁻¹ • volume.restrict (Ioc 0 L)

theorem isProbabilityMeasure_unif {L : ℝ} (hL : 0 < L) : IsProbabilityMeasure (unif L) := by
  constructor
  rw [unif, Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ, univ_inter,
    Real.volume_Ioc, sub_zero, smul_eq_mul, ENNReal.inv_mul_cancel
      (ENNReal.ofReal_pos.2 hL).ne' ENNReal.ofReal_ne_top]

/-- The averaged law at level `n`. -/
noncomputable def lawN (ρ : Plane →L[ℝ] ℝ) (P : Measure Config) (n : ℕ) : Measure Xsp :=
  ((unif (n + 1)).prod P).map fun p => Ξ ρ p.1 p.2

instance (n : ℕ) : IsProbabilityMeasure (unif ((n : ℝ) + 1)) :=
  isProbabilityMeasure_unif (by positivity)

theorem isProbabilityMeasure_lawN [IsProbabilityMeasure P] (n : ℕ) :
    IsProbabilityMeasure (lawN ρ P n) :=
  (Measure.isProbabilityMeasure_map_iff measurable_Ξ.aemeasurable).2 inferInstance

theorem lawN_apply {n : ℕ} {A : Set Xsp} (hA : MeasurableSet A) :
    lawN ρ P n A = ((unif (n + 1)).prod P) {p | Ξ ρ p.1 p.2 ∈ A} :=
  Measure.map_apply measurable_Ξ hA

/-- Closed constraints satisfied by every state have full measure at every level. -/
theorem lawN_eq_one_of_forall [IsProbabilityMeasure P] {n : ℕ} {A : Set Xsp}
    (hA : MeasurableSet A) (h : ∀ t ω, Ξ ρ t ω ∈ A) : lawN ρ P n A = 1 := by
  rw [lawN_apply hA]
  have : {p : ℝ × Config | Ξ ρ p.1 p.2 ∈ A} = univ := eq_univ_of_forall fun p => h p.1 p.2
  rw [this, measure_univ]

/-- The environment marginal is `P` at every level. -/
theorem map_envOf_lawN [IsProbabilityMeasure P] (n : ℕ) : (lawN ρ P n).map envOf = P := by
  rw [lawN, Measure.map_map continuous_envOf.measurable measurable_Ξ]
  have : (envOf ∘ fun p : ℝ × Config => Ξ ρ p.1 p.2) = Prod.snd := by
    funext p; exact envOf_Ξ p.1 p.2
  rw [this, Measure.map_snd_prod, measure_univ, one_smul]

/-! ### Tightness -/

/-- Each coordinate is dominated by a fixed random variable of the environment. -/
theorem lawN_coord_compl_le [IsProbabilityMeasure P] (n : ℕ) (i : Idx) {Y : Config → ℝ}
    (hb : ∀ t ω, |Ξ ρ t ω i| ≤ Y ω) (M : ℝ) :
    lawN ρ P n ((fun ξ : Xsp => ξ i) ⁻¹' (Icc (-M) M)ᶜ) ≤ P {ω | M < Y ω} := by
  rw [lawN_apply ((measurable_pi_apply i) measurableSet_Icc.compl)]
  calc ((unif (n + 1)).prod P) {p | Ξ ρ p.1 p.2 ∈ (fun ξ : Xsp => ξ i) ⁻¹' (Icc (-M) M)ᶜ}
      ≤ ((unif (n + 1)).prod P) (univ ×ˢ {ω | M < Y ω}) := by
        refine measure_mono fun p hp => ⟨mem_univ _, ?_⟩
        simp only [mem_preimage, mem_compl_iff, mem_Icc, not_and_or, not_le, mem_ofPred_eq] at hp
        have := hb p.1 p.2
        rw [abs_le] at this
        show M < Y p.2
        rcases hp with h | h <;> linarith
    _ = P {ω | M < Y ω} := by rw [Measure.prod_prod, measure_univ, one_mul]

/-- A real random variable exceeds `M` with probability tending to zero. -/
theorem exists_measure_lt_le [IsProbabilityMeasure P] {Y : Config → ℝ} (hY : Measurable Y)
    {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ M : ℝ, P {ω | M < Y ω} ≤ ε := by
  have hanti : Antitone fun n : ℕ => {ω | (n : ℝ) < Y ω} := fun a b hab ω hω =>
    show (a : ℝ) < Y ω from lt_of_le_of_lt (by exact_mod_cast hab) hω
  have hinter : (⋂ n : ℕ, {ω | (n : ℝ) < Y ω}) = ∅ := by
    ext ω
    simp only [mem_iInter, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall, not_lt]
    obtain ⟨n, hn⟩ := exists_nat_ge (Y ω)
    exact ⟨n, hn⟩
  have h := tendsto_measure_iInter_atTop (μ := P)
    (fun n => (measurableSet_lt measurable_const hY).nullMeasurableSet) hanti
    ⟨0, measure_ne_top _ _⟩
  rw [hinter, measure_empty] at h
  obtain ⟨n, hn⟩ := (h.eventually (ge_mem_nhds hε)).exists
  exact ⟨n, hn⟩

theorem abs_hit_sub_le (hρ : ρ ≠ 0) (t : ℝ) (ω : Config) (x y : ℤ × ℤ) :
    |hit ρ t ω x - hit ρ t ω y| ≤ passageTime ω x y := by
  have hx := hitE_ne_top (exists_lattice_ge hρ t) ω x
  have hy := hitE_ne_top (exists_lattice_ge hρ t) ω y
  have h1 := hitE_le_add (ρ := ρ) t ω x y
  have h2 := hitE_le_add (ρ := ρ) t ω y x
  rw [Shape.passageTime_symm ω y x] at h2
  have e1 : hit ρ t ω x ≤ passageTime ω x y + hit ρ t ω y := by
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.coe_ne_top, hy⟩) h1
    rwa [ENNReal.toReal_add ENNReal.coe_ne_top hy, ENNReal.coe_toReal] at this
  have e2 : hit ρ t ω y ≤ passageTime ω x y + hit ρ t ω x := by
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.coe_ne_top, hx⟩) h2
    rwa [ENNReal.toReal_add ENNReal.coe_ne_top hx, ENNReal.coe_toReal] at this
  rw [abs_le]
  constructor <;> linarith

/-- The dominating random variable of a coordinate. -/
noncomputable def coordBound : Idx → Config → ℝ
  | Sum.inl e => fun ω => ω e
  | Sum.inr (Sum.inl p) => fun ω => passageTime ω p.1 p.2
  | Sum.inr (Sum.inr _) => fun _ => 4

theorem measurable_coordBound (i : Idx) : Measurable (coordBound i) := by
  rcases i with e | p | x
  · exact (measurable_pi_apply e).coe_nnreal_real
  · exact Shape.measurable_passageTime_real p.1 p.2
  · exact measurable_const

theorem abs_Ξ_le (hρ : ρ ≠ 0) (t : ℝ) (ω : Config) (i : Idx) :
    |Ξ ρ t ω i| ≤ coordBound i ω := by
  rcases i with e | p | x
  · show |(ω e : ℝ)| ≤ ω e
    rw [abs_of_nonneg (NNReal.coe_nonneg _)]
  · exact abs_hit_sub_le hρ t ω p.1 p.2
  · show |(arrowCode (ρ := ρ) t ω x : ℝ)| ≤ 4
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast arrowCode_le t ω x

/-- **Tightness**: every coordinate of the averaged laws is uniformly tight. -/
theorem lawN_tight [IsProbabilityMeasure P] (hρ : ρ ≠ 0) (i : Idx) (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ K : Set ℝ, IsCompact K ∧ ∀ n, lawN ρ P n ((fun ξ : Xsp => ξ i) ⁻¹' Kᶜ) ≤ ε := by
  obtain ⟨M, hM⟩ := exists_measure_lt_le (measurable_coordBound i) hε (P := P)
  exact ⟨Icc (-M) M, isCompact_Icc, fun n =>
    (lawN_coord_compl_le n i (abs_Ξ_le hρ · · i) M).trans hM⟩

end AhlbergHoffman.R418.Exist
