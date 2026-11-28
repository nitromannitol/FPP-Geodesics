/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R418.Shield.Main

/-!
# A cheap boundary competitor

`exists_cheap`: on the triple event there are a deterministic line `{s = N}`, first-hit positions
`ta, tc` and a level `λ` with `P(t ≥ λ) > 0` such that, with positive probability, the boundary
competitor is cheaper than `λ` times every base-to-top distance (`Cheap`).

* Unbounded law: `N = 1`; the finitely many competitor costs are bounded
  by a deterministic `K` on an event of positive probability; take `λ = K`.
* Bounded law: with `M` the essential
  supremum and `m < M` the mean (`mean_lt_esssup`), `μ(z) ≤ m |z|₁`,
  so the shape theorem gives `T(o, z) ≤ c₀ |z|₁` for large `z`; with
  `m < c₀ < λ < M` and `ε = (λ - c₀) / (2 (M + λ))`, the narrow crossings of the `three` lemma give a
  deterministic `N` with gap `≤ εN`, and the competitor costs at most
  `M (c - a) + c₀ (N + |ta - a|) + M ε N < λ (N + |tq - tp|)`.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.R418.Shield

open Planar Trap Three
open Exist (wt)

variable {μ : PlaneNorm} {ρ : Plane →L[ℝ] ℝ} {F : Frame} {ω : Config} {P : Measure Config}

/-! ### The frame preserves the `ℓ¹` norm -/

theorem R_abs_add_abs_le (F : Frame) (z : ℤ × ℤ) :
    |(F.R z).1| + |(F.R z).2| ≤ |z.1| + |z.2| := by
  have hz : z = z.1 • ((1 : ℤ), (0 : ℤ)) + z.2 • ((0 : ℤ), (1 : ℤ)) := by ext <;> simp
  have hp := F.adj (x := 0) (y := (1, 0)) (by rw [squareLattice_adj_iff]; simp)
  have hq := F.adj (x := 0) (y := (0, 1)) (by rw [squareLattice_adj_iff]; simp)
  rw [map_zero, squareLattice_adj] at hp hq
  simp only [Prod.fst_zero, Prod.snd_zero, zero_sub, abs_neg] at hp hq
  have hRz : F.R z = z.1 • F.R (1, 0) + z.2 • F.R (0, 1) := by
    conv_lhs => rw [hz]
    rw [map_add, map_zsmul, map_zsmul]
  rw [hRz]
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  calc |z.1 * (F.R (1, 0)).1 + z.2 * (F.R (0, 1)).1| + |z.1 * (F.R (1, 0)).2 + z.2 * (F.R (0, 1)).2|
      ≤ (|z.1 * (F.R (1, 0)).1| + |z.2 * (F.R (0, 1)).1|) +
          (|z.1 * (F.R (1, 0)).2| + |z.2 * (F.R (0, 1)).2|) :=
        add_le_add (abs_add_le _ _) (abs_add_le _ _)
    _ = |z.1| * (|(F.R (1, 0)).1| + |(F.R (1, 0)).2|) +
          |z.2| * (|(F.R (0, 1)).1| + |(F.R (0, 1)).2|) := by
        simp only [abs_mul]; ring
    _ = |z.1| + |z.2| := by rw [hp, hq, mul_one, mul_one]

theorem R_abs_add_abs (F : Frame) (z : ℤ × ℤ) :
    |(F.R z).1| + |(F.R z).2| = |z.1| + |z.2| := by
  refine le_antisymm (R_abs_add_abs_le F z) ?_
  -- the inverse frame map preserves adjacency too
  have hadj : ∀ x y, squareLattice.Adj x y → squareLattice.Adj (F.R.symm x) (F.R.symm y) := by
    intro x y h
    rw [← F.adj_iff]; simpa using h
  have hp := hadj 0 (1, 0) (by rw [squareLattice_adj_iff]; simp)
  have hq := hadj 0 (0, 1) (by rw [squareLattice_adj_iff]; simp)
  rw [map_zero, squareLattice_adj] at hp hq
  simp only [Prod.fst_zero, Prod.snd_zero, zero_sub, abs_neg] at hp hq
  set w := F.R z
  have hz : z = F.R.symm w := by simp [w]
  have hw : w = w.1 • ((1 : ℤ), (0 : ℤ)) + w.2 • ((0 : ℤ), (1 : ℤ)) := by ext <;> simp
  have hRw : F.R.symm w = w.1 • F.R.symm (1, 0) + w.2 • F.R.symm (0, 1) := by
    conv_lhs => rw [hw]
    rw [map_add, map_zsmul, map_zsmul]
  rw [hz, hRw]
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  calc |w.1 * (F.R.symm (1, 0)).1 + w.2 * (F.R.symm (0, 1)).1| +
        |w.1 * (F.R.symm (1, 0)).2 + w.2 * (F.R.symm (0, 1)).2|
      ≤ (|w.1 * (F.R.symm (1, 0)).1| + |w.2 * (F.R.symm (0, 1)).1|) +
          (|w.1 * (F.R.symm (1, 0)).2| + |w.2 * (F.R.symm (0, 1)).2|) :=
        add_le_add (abs_add_le _ _) (abs_add_le _ _)
    _ = |w.1| * (|(F.R.symm (1, 0)).1| + |(F.R.symm (1, 0)).2|) +
          |w.2| * (|(F.R.symm (0, 1)).1| + |(F.R.symm (0, 1)).2|) := by
        simp only [abs_mul]; ring
    _ = |w.1| + |w.2| := by rw [hp, hq, mul_one, mul_one]

/-! ### The shape norm and the mean -/

theorem mu_le_integral [IsProbabilityMeasure P] (hP : AssumptionA1 P) (hμ : IsShapeNorm P μ)
    {v : ℤ × ℤ} (hv : v ≠ 0) : μ.1 (toPlane v) ≤ ∫ ω, (passageTime ω 0 v : ℝ) ∂P := by
  obtain ⟨F₀, hF, hiid, -, -⟩ := id hP
  have hint := integrable_passageTime_of_assumptionA1 hP 0 v
  have hne : (ae P).NeBot := ae_neBot.2 (IsProbabilityMeasure.ne_zero P)
  obtain ⟨ω, h1, h2⟩ := ((Shape.ae_tendsto_passageTime_div hiid hv hint).and hμ).exists
  have heq := tendsto_nhds_unique h1 (Exist.tendsto_radial h2 hv)
  rw [← heq]
  refine (ciInf_le ⟨0, ?_⟩ 0).trans (le_of_eq (by simp))
  rintro _ ⟨n, rfl⟩
  exact div_nonneg (integral_nonneg fun ω => NNReal.coe_nonneg _) (by positivity)

theorem mu_unit_le_mean [IsProbabilityMeasure P] {F₀ : Measure ℝ≥0} [IsProbabilityMeasure F₀]
    (hP : AssumptionA1 P) (hiid : IsIIDWeights P F₀) (hμ : IsShapeNorm P μ)
    (hint : Integrable (fun x : ℝ≥0 => (x : ℝ)) F₀) (k : Fin 4) (hk : Planar.unitVec k ≠ 0) :
    μ.1 (toPlane (Planar.unitVec k)) ≤ ∫ x, (x : ℝ) ∂F₀ := by
  refine (mu_le_integral hP hμ hk).trans ?_
  have hlaw := hiid.2 (Exist.nbrEdge 0 k)
  have hle : ∀ ω : Config, (passageTime ω 0 (Planar.unitVec k) : ℝ) ≤ ω (Exist.nbrEdge 0 k) :=
    fun ω => by
      have := Exist.passageTime_le_nbrEdge ω 0 k
      rw [zero_add] at this
      exact_mod_cast this
  have hint' : Integrable (fun ω : Config => (ω (Exist.nbrEdge 0 k) : ℝ)) P := by
    have h := hint
    rw [← hlaw.map_eq] at h
    exact (integrable_map_measure (by fun_prop) (measurable_pi_apply _).aemeasurable).1 h
  calc ∫ ω, (passageTime ω 0 (Planar.unitVec k) : ℝ) ∂P
      ≤ ∫ ω, (ω (Exist.nbrEdge 0 k) : ℝ) ∂P :=
        integral_mono_of_nonneg (Eventually.of_forall fun ω => NNReal.coe_nonneg _) hint'
          (Eventually.of_forall hle)
    _ = ∫ x, (x : ℝ) ∂F₀ := hlaw.integral_comp (f := fun x : ℝ≥0 => (x : ℝ))
        (by fun_prop)

theorem mu_le_mean_abs [IsProbabilityMeasure P] {F₀ : Measure ℝ≥0} [IsProbabilityMeasure F₀]
    (hP : AssumptionA1 P) (hiid : IsIIDWeights P F₀) (hμ : IsShapeNorm P μ)
    (hint : Integrable (fun x : ℝ≥0 => (x : ℝ)) F₀) (w : Plane) :
    μ.1 w ≤ (∫ x, (x : ℝ) ∂F₀) * (|w 0| + |w 1|) := by
  have h0 := mu_unit_le_mean hP hiid hμ hint 0 (by decide)
  have h1 := mu_unit_le_mean hP hiid hμ hint 1 (by decide)
  have e0 : toPlane (Planar.unitVec 0) = EuclideanSpace.single 0 1 := by
    ext i; fin_cases i <;> simp [toPlane, Planar.unitVec]
  have e1 : toPlane (Planar.unitVec 1) = EuclideanSpace.single 1 1 := by
    ext i; fin_cases i <;> simp [toPlane, Planar.unitVec]
  rw [e0] at h0
  rw [e1] at h1
  have hw : w = w 0 • EuclideanSpace.single 0 1 + w 1 • EuclideanSpace.single 1 1 :=
    Convex.decomp w
  calc μ.1 w = μ.1 (w 0 • EuclideanSpace.single 0 1 + w 1 • EuclideanSpace.single 1 1) := by
        rw [← hw]
    _ ≤ |w 0| * μ.1 (EuclideanSpace.single 0 1) + |w 1| * μ.1 (EuclideanSpace.single 1 1) := by
        refine (map_add_le_add _ _ _).trans (le_of_eq ?_)
        rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ _ := by nlinarith [abs_nonneg (w 0), abs_nonneg (w 1)]

/-- **Fast boundary** (display `fastboundary`): passage times grow at most at rate `c₀ > m` in the
`ℓ¹` norm of the frame. -/
theorem ae_fast [IsProbabilityMeasure P] {F₀ : Measure ℝ≥0} [IsProbabilityMeasure F₀]
    (hP : AssumptionA1 P) (hiid : IsIIDWeights P F₀) (hμ : IsShapeNorm P μ)
    (hint : Integrable (fun x : ℝ≥0 => (x : ℝ)) F₀) (F : Frame) :
    ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∀ c₀ > ∫ x, (x : ℝ) ∂F₀, ∀ᶠ z in cofinite,
      (passageTime ω x z : ℝ) ≤ c₀ * (|(F.R z).1 - (F.R x).1| + |(F.R z).2 - (F.R x).2|) := by
  filter_upwards [ae_forall_root_tendsto hiid hμ] with ω hω x c₀ hc₀
  have hev := ((hω x).eventually (gt_mem_nhds (sub_pos.2 hc₀))).and
    (Shape.tendsto_norm_toPlane_cofinite.eventually (eventually_gt_atTop 0))
  -- translate to `z = x + w`
  have ht : Tendsto (fun z : ℤ × ℤ => z - x) cofinite cofinite :=
    (Equiv.subRight x).injective.tendsto_cofinite
  filter_upwards [ht.eventually hev] with z ⟨h1, h2⟩
  simp only [add_sub_cancel] at h1
  rw [div_lt_iff₀ h2] at h1
  have hmu := mu_le_mean_abs hP hiid hμ hint (toPlane (z - x))
  have hl1 : ‖toPlane (z - x)‖ ≤ |(toPlane (z - x)) 0| + |(toPlane (z - x)) 1| := by
    have := norm_toPlane_le_abs_add_abs (z - x)
    simpa [toPlane] using this
  have hR := R_abs_add_abs F (z - x)
  rw [map_sub, Prod.fst_sub, Prod.snd_sub] at hR
  have hcoord : |(toPlane (z - x)) 0| + |(toPlane (z - x)) 1| =
      ((|(F.R z).1 - (F.R x).1| + |(F.R z).2 - (F.R x).2| : ℤ) : ℝ) := by
    rw [hR]; simp [toPlane]
  have habs := (le_abs_self _).trans_lt h1
  push_cast at hcoord
  rw [hcoord] at hmu hl1
  have hm0 : 0 ≤ ∫ x, (x : ℝ) ∂F₀ := integral_nonneg fun x => NNReal.coe_nonneg x
  have hc : 0 < c₀ - ∫ x, (x : ℝ) ∂F₀ := sub_pos.2 hc₀
  have key := mul_le_mul_of_nonneg_left hl1 hc.le
  calc (passageTime ω x z : ℝ)
      ≤ μ.1 (toPlane (z - x)) + (c₀ - ∫ x, (x : ℝ) ∂F₀) * ‖toPlane (z - x)‖ := by linarith
    _ ≤ (∫ x, (x : ℝ) ∂F₀) * (|((F.R z).1 : ℝ) - (F.R x).1| + |((F.R z).2 : ℝ) - (F.R x).2|) +
        (c₀ - ∫ x, (x : ℝ) ∂F₀) *
          (|((F.R z).1 : ℝ) - (F.R x).1| + |((F.R z).2 : ℝ) - (F.R x).2|) := add_le_add hmu key
    _ = c₀ * (|((F.R z).1 : ℝ) - (F.R x).1| + |((F.R z).2 : ℝ) - (F.R x).2|) := by ring
    _ = _ := by push_cast; ring

/-! ### Bounded laws -/

/-- The essential supremum of a bounded law. -/
theorem exists_esssup {F₀ : Measure ℝ≥0} [IsProbabilityMeasure F₀] (hF0 : ∀ x : ℝ≥0, F₀ {x} = 0)
    {M : ℝ≥0} (hM : F₀ (Ici M) = 0) :
    ∃ M₀ : ℝ≥0, F₀ (Ici M₀) = 0 ∧ ∀ lam : ℝ≥0, lam < M₀ → F₀ (Ici lam) ≠ 0 := by
  set S := {x : ℝ≥0 | F₀ (Ioi x) = 0}
  have hS : S.Nonempty := ⟨M, measure_mono_null Ioi_subset_Ici_self hM⟩
  set M₀ := sInf S
  have hIoi : F₀ (Ioi M₀) = 0 := by
    have hsub : Ioi M₀ ⊆ ⋃ n : ℕ, Ioi (M₀ + 1 / ((n : ℝ≥0) + 1)) := by
      intro x hx
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show (0 : ℝ) < x - M₀ by
        have : (M₀ : ℝ) < x := by exact_mod_cast hx
        linarith)
      refine mem_iUnion.2 ⟨n, mem_Ioi.2 ?_⟩
      have : ((M₀ + 1 / ((n : ℝ≥0) + 1) : ℝ≥0) : ℝ) < x := by push_cast; linarith
      exact_mod_cast this
    refine measure_mono_null hsub (measure_iUnion_null fun n => ?_)
    obtain ⟨y, hy, hylt⟩ := exists_lt_of_csInf_lt hS (show M₀ < M₀ + 1 / ((n : ℝ≥0) + 1) by
      have : (0 : ℝ≥0) < 1 / ((n : ℝ≥0) + 1) := by positivity
      exact lt_add_of_pos_right _ this)
    exact measure_mono_null (Ioi_subset_Ioi hylt.le) hy
  refine ⟨M₀, ?_, fun lam hlam h0 => ?_⟩
  · rw [← Ioi_insert]
    exact measure_union_null (hF0 M₀) hIoi |> measure_mono_null (by
      intro x hx; rcases hx with rfl | hx
      · exact Or.inl rfl
      · exact Or.inr hx)
  · have : lam ∈ S := measure_mono_null Ioi_subset_Ici_self h0
    exact absurd (csInf_le (OrderBot.bddBelow S) this) (not_le.2 hlam)

theorem mean_lt_esssup {F₀ : Measure ℝ≥0} [IsProbabilityMeasure F₀] (hF0 : ∀ x : ℝ≥0, F₀ {x} = 0)
    {M₀ : ℝ≥0} (hM₀ : F₀ (Ici M₀) = 0) :
    Integrable (fun x : ℝ≥0 => (x : ℝ)) F₀ ∧ ∫ x, (x : ℝ) ∂F₀ < M₀ := by
  have hlt : ∀ᵐ x ∂F₀, x < M₀ := by
    rw [ae_iff]
    have : {a : ℝ≥0 | ¬ a < M₀} = Ici M₀ := by ext; simp
    rw [this]; exact hM₀
  have hint : Integrable (fun x : ℝ≥0 => (x : ℝ)) F₀ := by
    refine Integrable.mono' (integrable_const (M₀ : ℝ)) (by fun_prop) ?_
    filter_upwards [hlt] with x hx
    rw [Real.norm_of_nonneg (NNReal.coe_nonneg x)]; exact_mod_cast hx.le
  refine ⟨hint, ?_⟩
  have hfi : Integrable (fun x : ℝ≥0 => (M₀ : ℝ) - x) F₀ := (integrable_const _).sub hint
  have h0 : 0 ≤ᵐ[F₀] fun x : ℝ≥0 => (M₀ : ℝ) - x := by
    filter_upwards [hlt] with x hx
    show (0 : ℝ) ≤ M₀ - x
    have : (x : ℝ) ≤ M₀ := by exact_mod_cast hx.le
    linarith
  have hpos : 0 < ∫ x, (fun x : ℝ≥0 => (M₀ : ℝ) - x) x ∂F₀ := by
    rw [integral_pos_iff_support_of_nonneg_ae h0 hfi]
    have : Function.support (fun x : ℝ≥0 => (M₀ : ℝ) - x) = {M₀}ᶜ := by
      ext x; simp [sub_eq_zero, eq_comm, NNReal.coe_inj]
    rw [this, measure_compl (measurableSet_singleton _) (measure_ne_top _ _), hF0, measure_univ]
    simp
  simp only at hpos
  rw [integral_sub (integrable_const _) hint, integral_const, probReal_univ, one_smul] at hpos
  linarith

/-! ### The cheap competitor -/

theorem wt_nonneg (ω : Config) (u v : ℤ × ℤ) : 0 ≤ wt ω u v := by
  unfold wt; split_ifs <;> simp

theorem cost_nonneg (ω : Config) (a N ta tp tq : ℤ) :
    0 ≤ (∑ k ∈ Finset.range (tp - a).toNat, wt ω (base F 0 (a + k)) (base F 0 (a + k + 1))) +
      (passageTime ω (base F 0 a) (base F N ta) : ℝ) +
      (∑ k ∈ Finset.range (tq - ta).toNat, wt ω (base F N (ta + k)) (base F N (ta + k + 1))) := by
  have h1 := Finset.sum_nonneg fun k (_ : k ∈ Finset.range (tp - a).toNat) =>
    wt_nonneg ω (base F 0 (a + k)) (base F 0 (a + k + 1))
  have h2 := Finset.sum_nonneg fun k (_ : k ∈ Finset.range (tq - ta).toNat) =>
    wt_nonneg ω (base F N (ta + k)) (base F N (ta + k + 1))
  have h3 := NNReal.coe_nonneg (passageTime ω (base F 0 a) (base F N ta))
  linarith

/-- The competitor cost of `Cheap`. -/
noncomputable def cost (F : Frame) (ω : Config) (a N ta tp tq : ℤ) : ℝ :=
  (∑ k ∈ Finset.range (tp - a).toNat, wt ω (base F 0 (a + k)) (base F 0 (a + k + 1))) +
    (passageTime ω (base F 0 a) (base F N ta) : ℝ) +
    (∑ k ∈ Finset.range (tq - ta).toNat, wt ω (base F N (ta + k)) (base F N (ta + k + 1)))

theorem cost_nonneg' (ω : Config) (a N ta tp tq : ℤ) : 0 ≤ cost F ω a N ta tp tq := by
  unfold cost; exact cost_nonneg ω a N ta tp tq

theorem cheap_iff (ω : Config) (a c N ta tc : ℤ) (lam : ℝ) :
    Cheap F ω a c N ta tc lam ↔ ∀ tp tq : ℤ, a < tp → tp < c → ta < tq → tq < tc →
      cost F ω a N ta tp tq < lam * (N + |tq - tp|) := Iff.rfl

/-- **The unbounded case.** -/
theorem exists_cheap_unbounded [IsProbabilityMeasure P] {F₀ : Measure ℝ≥0}
    (hunb : ∀ M : ℝ≥0, F₀ (Ici M) ≠ 0) {a b c : ℤ} (hpos : P (tripleEv F μ ρ a b c) ≠ 0) :
    ∃ ta tc : ℤ, ∃ lam : ℝ≥0, F₀ (Ici lam) ≠ 0 ∧
      P {ω | ω ∈ tripleEv F μ ρ a b c ∧ fhT F (upper F μ ρ ω (base F 0 a)) 1 = ta ∧
        fhT F (upper F μ ρ ω (base F 0 c)) 1 = tc ∧ Cheap F ω a c 1 ta tc lam} ≠ 0 := by
  classical
  set S : ℤ → ℤ → ℕ → Set Config := fun ta tc K => {ω | ω ∈ tripleEv F μ ρ a b c ∧
    fhT F (upper F μ ρ ω (base F 0 a)) 1 = ta ∧ fhT F (upper F μ ρ ω (base F 0 c)) 1 = tc ∧
      Cheap F ω a c 1 ta tc ((K : ℝ≥0) : ℝ)}
  have hcover : tripleEv F μ ρ a b c ⊆ ⋃ ta, ⋃ tc, ⋃ K : ℕ, S ta tc K := by
    intro ω hω
    obtain ⟨ta, hta⟩ : ∃ t, fhT F (upper F μ ρ ω (base F 0 a)) 1 = t := ⟨_, rfl⟩
    obtain ⟨tc, htc⟩ : ∃ t, fhT F (upper F μ ρ ω (base F 0 c)) 1 = t := ⟨_, rfl⟩
    obtain ⟨Sc, hSc⟩ : ∃ x, ∑ p ∈ Finset.Ioo a c ×ˢ Finset.Ioo ta tc, cost F ω a 1 ta p.1 p.2 = x :=
      ⟨_, rfl⟩
    refine mem_iUnion.2 ⟨ta, mem_iUnion.2 ⟨tc, mem_iUnion.2 ⟨⌈Sc⌉₊ + 1, hω, hta, htc, ?_⟩⟩⟩
    intro tp tq h1 h2 h3 h4
    have hle : cost F ω a 1 ta tp tq ≤ Sc := by
      rw [← hSc]
      exact Finset.single_le_sum (f := fun p : ℤ × ℤ => cost F ω a 1 ta p.1 p.2)
        (fun p _ => cost_nonneg' ω a 1 ta p.1 p.2) (a := (tp, tq))
        (Finset.mem_product.2 ⟨Finset.mem_Ioo.2 ⟨h1, h2⟩, Finset.mem_Ioo.2 ⟨h3, h4⟩⟩)
    have hK : Sc < ((⌈Sc⌉₊ + 1 : ℕ) : ℝ) := by
      push_cast; linarith [Nat.le_ceil Sc]
    have hab0 : (0 : ℝ) ≤ |((tq : ℝ) - tp)| := abs_nonneg _
    have hKpos : (0 : ℝ) ≤ ((⌈Sc⌉₊ + 1 : ℕ) : ℝ) := by positivity
    show cost F ω a 1 ta tp tq < (((⌈Sc⌉₊ + 1 : ℕ) : ℝ≥0) : ℝ) * ((1 : ℤ) + |tq - tp|)
    push_cast at hK hKpos ⊢
    nlinarith
  by_contra hall
  refine hpos (measure_mono_null hcover (measure_iUnion_null fun ta =>
    measure_iUnion_null fun tc => measure_iUnion_null fun K => ?_))
  by_contra hK
  exact hall ⟨ta, tc, K, hunb _, hK⟩

theorem tendsto_base_cofinite (F : Frame) (t : ℕ → ℤ) :
    Tendsto (fun N : ℕ => base F N (t N)) atTop cofinite := by
  have h1 : Tendsto (fun N : ℕ => ((N : ℤ), t N)) atTop cofinite := by
    intro T hT
    rw [Filter.mem_map]
    obtain ⟨M, hM⟩ := (show Tᶜ.Finite from hT).bddAbove
    obtain ⟨K, hK⟩ := exists_nat_gt M.1
    filter_upwards [eventually_gt_atTop K] with N hN
    by_contra hNT
    have := (hM hNT).1
    simp only at this
    omega
  exact F.R.symm.injective.tendsto_cofinite.comp h1

/-- **The bounded case.** -/
theorem exists_cheap_bounded [IsProbabilityMeasure P] (hP : AssumptionA1 P)
    (hμ : IsShapeNorm P μ) {B : Barriers μ ρ F} (hreg : ∀ᵐ ω ∂P, Regular B ω)
    {F₀ : Measure ℝ≥0} [IsProbabilityMeasure F₀] (hiid : IsIIDWeights P F₀)
    (hF0 : ∀ x : ℝ≥0, F₀ {x} = 0) {M₀ : ℝ≥0} (hM₀ : F₀ (Ici M₀) = 0)
    (hlow : ∀ lam : ℝ≥0, lam < M₀ → F₀ (Ici lam) ≠ 0) {a b c : ℤ} (hab : a < b) (hbc : b < c)
    (hpos : P (tripleEv F μ ρ a b c) ≠ 0) :
    ∃ N ta tc : ℤ, ∃ lam : ℝ≥0, 1 ≤ N ∧ F₀ (Ici lam) ≠ 0 ∧
      P {ω | ω ∈ tripleEv F μ ρ a b c ∧ fhT F (upper F μ ρ ω (base F 0 a)) N = ta ∧
        fhT F (upper F μ ρ ω (base F 0 c)) N = tc ∧ Cheap F ω a c N ta tc lam} ≠ 0 := by
  classical
  obtain ⟨hint, hm⟩ := mean_lt_esssup hF0 hM₀
  set m := ∫ x, (x : ℝ) ∂F₀
  have hm0 : 0 ≤ m := integral_nonneg fun x => NNReal.coe_nonneg x
  set c₀ : ℝ := (2 * m + M₀) / 3
  set l : ℝ := (m + 2 * M₀) / 3
  have hl0 : 0 ≤ l := by positivity
  set lam : ℝ≥0 := ⟨l, hl0⟩
  have hlamM : lam < M₀ := by
    show (m + 2 * M₀) / 3 < (M₀ : ℝ)
    linarith
  have hc₀m : m < c₀ := by show m < (2 * m + M₀) / 3; linarith
  have hlc : c₀ < l := by show (2 * m + M₀) / 3 < (m + 2 * M₀) / 3; linarith
  set ε : ℝ := (l - c₀) / (2 * (M₀ + l))
  have hMl : 0 < (M₀ : ℝ) + l := by
    have : (0 : ℝ) ≤ M₀ := NNReal.coe_nonneg _
    linarith
  have hε : 0 < ε := div_pos (by linarith) (by positivity)
  have hεe : ((M₀ : ℝ) + l) * ε = (l - c₀) / 2 := by
    simp only [ε]; field_simp
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (2 * ((M₀ : ℝ) + l) * (c - a) / (l - c₀))
  -- almost sure inputs
  have hnar := ae_narrow hP hreg (hab.trans hbc)
  have hfast := ae_fast hP hiid hμ hint F
  have hwt : ∀ᵐ ω ∂P, ∀ e, (ω e : ℝ) ≤ M₀ := by
    refine ae_all_iff.2 fun e => ?_
    refine ae_of_ae_map (μ := P) (f := fun ω : Config => ω e) (measurable_pi_apply e).aemeasurable
      (p := fun x : ℝ≥0 => (x : ℝ) ≤ M₀) ?_
    rw [(hiid.2 e).map_eq, ae_iff]
    refine measure_mono_null (fun x hx => ?_) hM₀
    simp only [mem_ofPred_eq, not_le] at hx
    exact mem_Ici.2 (by exact_mod_cast hx.le)
  have hwtle : ∀ ω : Config, (∀ e, (ω e : ℝ) ≤ M₀) → ∀ u v, wt ω u v ≤ M₀ := by
    intro ω hω u v
    unfold wt; split_ifs
    · exact hω _
    · exact NNReal.coe_nonneg _
  by_contra hall
  simp only [not_exists, not_and, not_not] at hall
  refine hpos (measure_mono_null (fun ω hω => ?_) (measure_union_null
    (ae_iff.1 (hreg.and (hnar.and (hfast.and hwt)))) (measure_iUnion_null fun N : ℕ =>
      measure_iUnion_null fun ta => measure_iUnion_null fun tc =>
        measure_iUnion_null fun (_ : N₁ + 1 ≤ N) => hall N ta tc lam (by omega) (hlow _ hlamM))))
  by_cases hgood : Regular B ω ∧ (ω ∈ pairEv F μ ρ a c → ∀ ε > 0, ∃ᶠ N : ℕ in atTop,
      (gap F μ ρ ω a c N : ℝ) ≤ ε * N) ∧ (∀ x : ℤ × ℤ, ∀ c₀ > ∫ x, (x : ℝ) ∂F₀, ∀ᶠ z in cofinite,
        (passageTime ω x z : ℝ) ≤ c₀ * (|(F.R z).1 - (F.R x).1| + |(F.R z).2 - (F.R x).2|)) ∧
      ∀ e, (ω e : ℝ) ≤ M₀
  swap
  · exact Or.inl hgood
  right
  obtain ⟨hr, hn, hf, hw⟩ := hgood
  have hpair : ω ∈ pairEv F μ ρ a c := ⟨hω.2.1, hω.2.2.2.1, hω.2.2.2.2.2⟩
  set A := upper F μ ρ ω (base F 0 a)
  -- a good line
  have hfastN := (tendsto_base_cofinite F (fun N => fhT F A N)).eventually
    (hf (base F 0 a) c₀ hc₀m)
  obtain ⟨N, hgapN, hTN, hNN⟩ := ((hn hpair ε hε).and_eventually
    (hfastN.and (eventually_ge_atTop (N₁ + 1)))).exists
  refine mem_iUnion.2 ⟨N, mem_iUnion.2 ⟨fhT F A N, mem_iUnion.2 ⟨fhT F (upper F μ ρ ω
    (base F 0 c)) N, mem_iUnion.2 ⟨hNN, hω, rfl, rfl, ?_⟩⟩⟩⟩
  -- the cost estimate
  set ta := fhT F A N
  set tc := fhT F (upper F μ ρ ω (base F 0 c)) N
  intro tp tq h1 h2 h3 h4
  simp only [R_base] at hTN
  have hgap : (tc : ℝ) - ta ≤ ε * N := by
    have : ((tc - ta : ℤ) : ℝ) ≤ ε * N := by simpa [gap] using hgapN
    push_cast at this; exact this
  have hbase : (∑ k ∈ Finset.range (tp - a).toNat, wt ω (base F 0 (a + k))
      (base F 0 (a + k + 1))) ≤ M₀ * (c - a) := by
    refine (Finset.sum_le_sum fun k _ => hwtle ω hw _ _).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have : ((tp - a).toNat : ℝ) ≤ c - a := by
      have : ((tp - a).toNat : ℤ) ≤ c - a := by omega
      exact_mod_cast this
    nlinarith [NNReal.coe_nonneg M₀]
  have htop : (∑ k ∈ Finset.range (tq - ta).toNat, wt ω (base F N (ta + k))
      (base F N (ta + k + 1))) ≤ M₀ * (ε * N) := by
    refine (Finset.sum_le_sum fun k _ => hwtle ω hw _ _).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have : ((tq - ta).toNat : ℝ) ≤ ε * N := by
      have : ((tq - ta).toNat : ℤ) ≤ tc - ta := by omega
      have h' : (((tq - ta).toNat : ℤ) : ℝ) ≤ ((tc - ta : ℤ) : ℝ) := by exact_mod_cast this
      push_cast at h' ⊢
      linarith
    nlinarith [NNReal.coe_nonneg M₀]
  have hT : (passageTime ω (base F 0 a) (base F N ta) : ℝ) ≤ c₀ * (N + |(ta : ℝ) - a|) := by
    have := hTN
    push_cast at this ⊢
    simpa [abs_of_nonneg (show (0 : ℝ) ≤ N by positivity)] using this
  have htri : |(ta : ℝ) - a| ≤ (tq - ta) + |(tq : ℝ) - tp| + (tp - a) := by
    have := abs_sub_le (ta : ℝ) tq a
    have := abs_sub_le (tq : ℝ) tp a
    have e1 : |(ta : ℝ) - tq| = tq - ta := by
      rw [abs_sub_comm, abs_of_nonneg (by exact_mod_cast (sub_nonneg.2 h3.le))]
    have e2 : |(tp : ℝ) - a| = tp - a := abs_of_nonneg (by exact_mod_cast (sub_nonneg.2 h1.le))
    linarith
  have hN₁' : 2 * ((M₀ : ℝ) + l) * (c - a) < (l - c₀) * N := by
    have hNr : (N₁ : ℝ) + 1 ≤ N := by exact_mod_cast hNN
    rw [div_lt_iff₀ (by linarith)] at hN₁
    nlinarith
  have hca : ((c : ℝ) - a) ≥ 0 := by
    have : (a : ℝ) < c := by exact_mod_cast hab.trans hbc
    linarith
  have htq : (tq : ℝ) - ta ≤ ε * N := by
    have : (tq : ℝ) < tc := by exact_mod_cast h4
    linarith
  have htp : (tp : ℝ) - a ≤ c - a := by
    have : (tp : ℝ) < c := by exact_mod_cast h2
    linarith
  show cost F ω a N ta tp tq < l * (N + |tq - tp|)
  unfold cost
  push_cast
  have hX : 0 ≤ |(ta : ℝ) - a| := abs_nonneg _
  have key1 := mul_le_mul_of_nonneg_left htri hl0
  have k2 := mul_le_mul_of_nonneg_left htq hl0
  have k3 := mul_le_mul_of_nonneg_left htp hl0
  have k4 : ((M₀ : ℝ) + l) * ε * N = (l - c₀) / 2 * N := by rw [hεe]
  have k5 := mul_nonneg (le_of_lt (sub_pos.2 hlc)) hX
  nlinarith

/-- **A cheap competitor exists** with positive probability on the triple event. -/
theorem exists_cheap [IsProbabilityMeasure P] (hP : AssumptionA1 P) (hμ : IsShapeNorm P μ)
    {B : Barriers μ ρ F} (hreg : ∀ᵐ ω ∂P, Regular B ω) {F₀ : Measure ℝ≥0}
    [IsProbabilityMeasure F₀] (hiid : IsIIDWeights P F₀) (hF0 : ∀ x : ℝ≥0, F₀ {x} = 0)
    {a b c : ℤ} (hab : a < b) (hbc : b < c) (hpos : P (tripleEv F μ ρ a b c) ≠ 0) :
    ∃ N ta tc : ℤ, ∃ lam : ℝ≥0, 1 ≤ N ∧ F₀ (Ici lam) ≠ 0 ∧
      P {ω | ω ∈ tripleEv F μ ρ a b c ∧ fhT F (upper F μ ρ ω (base F 0 a)) N = ta ∧
        fhT F (upper F μ ρ ω (base F 0 c)) N = tc ∧ Cheap F ω a c N ta tc lam} ≠ 0 := by
  by_cases hbdd : ∃ M : ℝ≥0, F₀ (Ici M) = 0
  · obtain ⟨M, hM⟩ := hbdd
    obtain ⟨M₀, hM₀, hlow⟩ := exists_esssup hF0 hM
    exact exists_cheap_bounded hP hμ hreg hiid hF0 hM₀ hlow hab hbc hpos
  · push Not at hbdd
    obtain ⟨ta, tc, lam, hlam, hp⟩ := exists_cheap_unbounded (F := F) (μ := μ) (ρ := ρ) hbdd hpos
    exact ⟨1, ta, tc, lam, le_rfl, hlam, hp⟩

end AhlbergHoffman.R418.Shield
