/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartE.Core
public import AhlbergHoffman.A2.PartE.Route.CrossGood
public import AhlbergHoffman.A2.PartE.Route.CrossMeasurable
public import AhlbergHoffman.A2.PartB.CornerFlux.Current
public import AhlbergHoffman.A2.PartB.CornerFlux.Direction3.Orbit
public import AhlbergHoffman.A2.PartB.CornerFlux.Marked

/-!
# The orbit bookkeeping of the backward iterates

For `P_+`-almost every `χ` and every `n`, the backward iterate `S^{-n} χ = (S⁻¹)^n χ` is at the reference cell, lives in
the environment `θ_{z_{-n}} ω` at the parameter `r_{z_{-n}}(t)`, and its crossed vertices are those of `χ` of index
`k - n` moved by `-z_{-n}` (`ae_crossBack_iterate_orbit_route`).

* `crossOrbit_rParam_comp`: `r_w^{θ_z ω} ∘ r_z^ω = r_{z+w}^ω` on `Ω` (the proof of
  `Cur.rParam_rParam` with the shifted speeds `m_w^{θ_z ω}(r_z(t)) m_z^ω(t) = m_{z+w}^ω(t)`);
* `crossOrbit_orbit`: for a reference state `χ` with `ω ∈ Ω` such that the translated profile law holds along the whole
  backward orbit, the orbit bookkeeping holds (`orbit_edge_corr`, the covariance of the successor and predecessor);
* `crossOrbit_ae_transAt`: the translated profile law holds along the whole backward orbit `M`-almost surely (the
  current is invariant under the translated successor and the law holds almost surely for the level measure).
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal

namespace AhlbergHoffman.A2.PartE

open PartB.CornerFlux PartB.CornerFlux.Contour PartB.CornerFlux.CrossingState PartD

/-! ### The composition of the reparametrizations -/

section Param

variable {ω : Config} {Ga Gb : Config → Vertex → Ray} {L : Config → ℝ} {B : Config → ℝ → Cocycle}
  {τ : Config → ℕ → ℝ} {σ : Config → ℕ → Ray} {Ba Bb : Config → Cocycle}

/-- The integral of a nonnegative integrable speed, as a lower integral. -/
theorem crossOrbit_ofReal_rParam {ω' : Config} (w : Vertex) {x : ℝ} (hx : 0 ≤ x)
    (hint : IntegrableOn (fun u => mShift B ω' w u) (Ioc 0 x)) :
    ENNReal.ofReal (rParam L B ω' w x) =
      ∫⁻ u in Ioo 0 x, ENNReal.ofReal (mShift B ω' w u) := by
  unfold rParam
  rw [intervalIntegral.integral_of_le hx, ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun u => Cur.mShift_nonneg _ _ _ _)]
  exact setLIntegral_congr Ioo_ae_eq_Ioc.symm

/-- The shifted speeds compose: `m_w^{θ_z ω}(r_z(t)) m_z^ω(t) = m_{z+w}^ω(t)` almost everywhere. -/
theorem crossOrbit_ae_mShift_comp
    (hd : ∀ x y, Measurable (fun p : Config × ℝ => deriv (fun r => B p.1 r x y) p.2))
    {z : Vertex} (w : Vertex)
    (hω : VariationPath ω Ga Gb (L ω) (B ω) (τ ω) (σ ω) (Ba ω) (Bb ω))
    (hω' : VariationPath (latticeShift z ω) Ga Gb (L (latticeShift z ω)) (B (latticeShift z ω))
      (τ (latticeShift z ω)) (σ (latticeShift z ω)) (Ba (latticeShift z ω))
      (Bb (latticeShift z ω)))
    (hcov : ∀ t, t ∈ Icc 0 (L ω) → ∀ x y,
      B (latticeShift z ω) (rParam L B ω z t) x y = B ω t (x + z) (y + z))
    (hlen : rParam L B ω z (L ω) = L (latticeShift z ω))
    (himg : rParam L B ω z '' Icc 0 (L ω) = Icc 0 (L (latticeShift z ω))) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 (L ω)),
      mShift B (latticeShift z ω) w (rParam L B ω z t) * mShift B ω z t = mShift B ω (z + w) t := by
  filter_upwards [Cur.ae_deriv_chain hd hω hω' hcov hlen himg] with t hc
  have hmpos : 0 < mShift B ω z t := lt_of_lt_of_le (inv_pos.2 (Marked.shiftConst_pos z)) hc.1.1
  have key : ∀ e : EdgeIndex,
      edgeCoeff (shiftEdge w e) *
        |deriv (fun r => edgeValue (B (latticeShift z ω) r) e) (rParam L B ω z t)| *
        mShift B ω z t =
      edgeCoeff (shiftEdge (z + w) (e.1 + z, e.2)) * Marked.speedE (B ω) (e.1 + z, e.2) t := by
    intro e
    have h := hc.2 e.1 (edgeHead e)
    have h' : deriv (fun r => edgeValue (B ω r) (e.1 + z, e.2)) t =
        deriv (fun r => edgeValue (B (latticeShift z ω) r) e) (rParam L B ω z t) *
          mShift B ω z t := by
      unfold edgeValue
      rw [Cur.edgeHead_shift]
      exact h.symm
    have hs : shiftEdge (z + w) (e.1 + z, e.2) = shiftEdge w e := by
      simp only [shiftEdge, Prod.mk.injEq, and_true]
      abel
    rw [hs, mul_assoc]
    congr 1
    unfold Marked.speedE
    rw [h', abs_mul, abs_of_pos hmpos]
  have e1 : mShift B (latticeShift z ω) w (rParam L B ω z t) =
      ∑' e : EdgeIndex, edgeCoeff (shiftEdge w e) *
        |deriv (fun r => edgeValue (B (latticeShift z ω) r) e) (rParam L B ω z t)| := rfl
  rw [e1, ← tsum_mul_right]
  simp_rw [key]
  let eq : EdgeIndex ≃ EdgeIndex :=
    Equiv.prodCongr (Equiv.addRight z) (Equiv.refl (Fin 2))
  exact Equiv.tsum_eq eq (fun e' => edgeCoeff (shiftEdge (z + w) e') * Marked.speedE (B ω) e' t)

/-- The reparametrizations compose: `r_w^{θ_z ω}(r_z^ω(t)) = r_{z+w}^ω(t)` for `t ∈ (0, 𝔏(ω))`. -/
theorem crossOrbit_rParam_comp_aux
    (hd : ∀ x y, Measurable (fun p : Config × ℝ => deriv (fun r => B p.1 r x y) p.2))
    {z : Vertex} (w : Vertex)
    (hω : VariationPath ω Ga Gb (L ω) (B ω) (τ ω) (σ ω) (Ba ω) (Bb ω))
    (hω' : VariationPath (latticeShift z ω) Ga Gb (L (latticeShift z ω)) (B (latticeShift z ω))
      (τ (latticeShift z ω)) (σ (latticeShift z ω)) (Ba (latticeShift z ω))
      (Bb (latticeShift z ω)))
    (hlen : rParam L B ω z (L ω) = L (latticeShift z ω))
    (himg : rParam L B ω z '' Icc 0 (L ω) = Icc 0 (L (latticeShift z ω)))
    (h4 : ∀ᵐ v ∂volume.restrict (Ioo 0 (L ω)),
      mShift B (latticeShift z ω) w (rParam L B ω z v) * mShift B ω z v = mShift B ω (z + w) v)
    {t : ℝ} (ht : t ∈ Ioo 0 (L ω)) :
    rParam L B (latticeShift z ω) w (rParam L B ω z t) = rParam L B ω (z + w) t := by
  have hsec : ∀ {f : Config × ℝ → ℝ}, Measurable f → Measurable (fun t => f (ω, t)) :=
    fun hf => hf.comp measurable_prodMk_left
  have hsec' : ∀ {f : Config × ℝ → ℝ}, Measurable f →
      Measurable (fun t => f (latticeShift z ω, t)) := fun hf => hf.comp measurable_prodMk_left
  have hspeed : ∀ e, Measurable (Marked.speedE (B ω) e) := fun e =>
    continuous_abs.measurable.comp (hsec (Marked.measurable_deriv_edge hd e))
  have hspeed' : ∀ e, Measurable (Marked.speedE (B (latticeShift z ω)) e) := fun e =>
    continuous_abs.measurable.comp (hsec' (Marked.measurable_deriv_edge hd e))
  have hK := Marked.shiftConst_pos z
  have hbd : ∀ᵐ t ∂volume.restrict (Ioo 0 (L ω)),
      (Marked.shiftConst z)⁻¹ ≤ mShift B ω z t ∧ mShift B ω z t ≤ Marked.shiftConst z :=
    ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioc_self (Marked.speed_bounds hω hspeed z)
  have hbd' : ∀ᵐ u ∂volume.restrict (Ioo 0 (L (latticeShift z ω))),
      (Marked.shiftConst w)⁻¹ ≤ mShift B (latticeShift z ω) w u ∧
        mShift B (latticeShift z ω) w u ≤ Marked.shiftConst w :=
    ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioc_self
      (Marked.speed_bounds hω' hspeed' w)
  have hbd3 : ∀ᵐ v ∂volume.restrict (Ioo 0 (L ω)),
      (Marked.shiftConst (z + w))⁻¹ ≤ mShift B ω (z + w) v ∧
        mShift B ω (z + w) v ≤ Marked.shiftConst (z + w) :=
    ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioc_self (Marked.speed_bounds hω hspeed (z + w))
  have hm : Measurable (fun t => mShift B ω z t) := hsec (Marked.measurable_mShift hd z)
  have hm' : Measurable (fun u => mShift B (latticeShift z ω) w u) :=
    hsec' (Marked.measurable_mShift hd w)
  have hm3 : Measurable (fun t => mShift B ω (z + w) t) := hsec (Marked.measurable_mShift hd (z + w))
  have hr : Measurable (fun t => rParam L B ω z t) := hsec (Marked.measurable_rParam hd L z)
  have hmap := Marked.map_param_withDensity hω.length_pos (inv_pos.2 hK) hm hr hbd
    (fun t _ => rfl) hlen himg
  have hx := Cur.rParam_mem_Ioo hd hω hlen ht
  set x := rParam L B ω z t with hxdef
  -- strict monotonicity of the shifted parameter on `[0, L ω]`
  have hsub := fun {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ L ω) =>
    Marked.sub_ge_of_bounds (r := fun t => rParam L B ω z t) hm hbd (fun t _ => rfl) hs hst ht
  have hstrict : ∀ {s t : ℝ}, 0 ≤ s → s < t → t ≤ L ω → rParam L B ω z s < rParam L B ω z t := by
    intro s t hs hst ht
    have := hsub hs hst.le ht
    nlinarith [mul_pos (inv_pos.2 hK) (sub_pos.2 hst)]
  have hiff : ∀ v ∈ Ioo 0 (L ω), rParam L B ω z v < x ↔ v < t := by
    intro v hv
    constructor
    · intro h
      by_contra hvt
      push Not at hvt
      have hle : x ≤ rParam L B ω z v := by
        rcases hvt.eq_or_lt with h' | h'
        · rw [hxdef, h']
        · exact (hstrict ht.1.le h' hv.2.le).le
      exact absurd h (not_lt.2 hle)
    · intro h; exact hstrict hv.1.le h ht.2.le
  -- the integral of the shifted speed of `θ_z ω` up to `x`
  have hint : IntegrableOn (fun u => mShift B (latticeShift z ω) w u) (Ioc 0 x) :=
    (Marked.integrableOn_of_bounds hm' hbd').mono_set (Ioc_subset_Ioc le_rfl hx.2.le)
  have hint3 : IntegrableOn (fun u => mShift B ω (z + w) u) (Ioc 0 t) :=
    (Marked.integrableOn_of_bounds hm3 hbd3).mono_set (Ioc_subset_Ioc le_rfl ht.2.le)
  have hA := crossOrbit_ofReal_rParam (L := L) (B := B) w hx.1.le hint
  have hg : Measurable ((Iio x).indicator
      (fun u => ENNReal.ofReal (mShift B (latticeShift z ω) w u))) :=
    (hm'.ennreal_ofReal).indicator measurableSet_Iio
  have hB : ∫⁻ u in Ioo 0 x, ENNReal.ofReal (mShift B (latticeShift z ω) w u) =
      ∫⁻ u in Ioo 0 (L (latticeShift z ω)), (Iio x).indicator
        (fun u => ENNReal.ofReal (mShift B (latticeShift z ω) w u)) u := by
    rw [lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
    congr 2
    ext u
    simp only [mem_inter_iff, mem_Iio, mem_Ioo]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h2, h1, h2.trans hx.2⟩
    · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
  have hC : ∫⁻ u in Ioo 0 (L (latticeShift z ω)), (Iio x).indicator
        (fun u => ENNReal.ofReal (mShift B (latticeShift z ω) w u)) u =
      ∫⁻ v in Ioo 0 (L ω), ENNReal.ofReal (mShift B ω z v) *
        (Iio x).indicator (fun u => ENNReal.ofReal (mShift B (latticeShift z ω) w u))
          (rParam L B ω z v) := by
    rw [← hmap, lintegral_map hg hr]
    exact lintegral_withDensity_eq_lintegral_mul _ hm.ennreal_ofReal (hg.comp hr)
  have hD : ∫⁻ v in Ioo 0 (L ω), ENNReal.ofReal (mShift B ω z v) *
        (Iio x).indicator (fun u => ENNReal.ofReal (mShift B (latticeShift z ω) w u))
          (rParam L B ω z v) =
      ∫⁻ v in Ioo 0 (L ω), (Iio t).indicator
        (fun v => ENNReal.ofReal (mShift B ω (z + w) v)) v := by
    refine lintegral_congr_ae ?_
    filter_upwards [h4, ae_restrict_mem measurableSet_Ioo] with v hv hvm
    by_cases hlt : v < t
    · have : rParam L B ω z v < x := (hiff v hvm).2 hlt
      rw [indicator_of_mem (show rParam L B ω z v ∈ Iio x from this),
        indicator_of_mem (show v ∈ Iio t from hlt), ← ENNReal.ofReal_mul (Cur.mShift_nonneg _ _ _ _),
        mul_comm, hv]
    · have : ¬ rParam L B ω z v < x := fun h => hlt ((hiff v hvm).1 h)
      rw [indicator_of_notMem (show rParam L B ω z v ∉ Iio x from this),
        indicator_of_notMem (show v ∉ Iio t from hlt), mul_zero]
  have hE : ∫⁻ v in Ioo 0 (L ω), (Iio t).indicator
        (fun v => ENNReal.ofReal (mShift B ω (z + w) v)) v =
      ENNReal.ofReal (rParam L B ω (z + w) t) := by
    rw [crossOrbit_ofReal_rParam (L := L) (B := B) (z + w) ht.1.le hint3,
      lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
    have : Iio t ∩ Ioo 0 (L ω) = Ioo 0 t := by
      ext u
      simp only [mem_inter_iff, mem_Iio, mem_Ioo]
      constructor
      · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨h2, h1, h2.trans ht.2⟩
    rw [this]
  have hfin : ENNReal.ofReal (rParam L B (latticeShift z ω) w x) =
      ENNReal.ofReal (rParam L B ω (z + w) t) := by
    rw [hA, hB, hC, hD, hE]
  have h0 : 0 ≤ rParam L B (latticeShift z ω) w x := by
    unfold rParam
    exact intervalIntegral.integral_nonneg hx.1.le fun u _ => Cur.mShift_nonneg _ _ _ _
  have h0' : 0 ≤ rParam L B ω (z + w) t := by
    unfold rParam
    exact intervalIntegral.integral_nonneg ht.1.le fun u _ => Cur.mShift_nonneg _ _ _ _
  exact (ENNReal.ofReal_eq_ofReal_iff h0 h0').1 hfin

end Param

section Composition

variable {P : Measure Config} {Gm Ga Gb : Config → Vertex → Ray} {D : VarData} {G : ContourField}
  {Ω : Set Config}

/-- The shifted parameter maps `[0, 𝔏(ω)]` onto `[0, 𝔏(θ_z ω)]` for `ω ∈ Ω` (continuity, monotonicity, the values at the
ends). -/
theorem crossOrbit_rParam_image (hD : IsVarParam P Ga Gb D)
    (hΩ : IsContourEvent P Gm Ga Gb D G Ω) {ω : Config} (hω : ω ∈ Ω) (z : Vertex) :
    rParam D.L D.b ω z '' Icc 0 (D.L ω) = Icc 0 (D.L (latticeShift z ω)) := by
  have hpath := hΩ.path ω hω
  have hcont := crossGood_continuousOn_rParam (L := D.L) (B := D.b) (τ := D.τ) (σ := D.σ)
    (Ba := fun ω => D.b ω 0) (Bb := fun ω => D.b ω (D.L ω)) hD.family.deriv_measurable hpath z
  have hle : (0 : ℝ) ≤ D.L ω := hpath.length_pos.le
  have h0 := hΩ.param_zero ω hω z
  have hL := hΩ.param_length ω hω z
  have hm := hΩ.param_monotone ω hω z
  apply Set.Subset.antisymm
  · rintro _ ⟨t, ht, rfl⟩
    exact ⟨h0 ▸ hm ⟨le_rfl, hle⟩ ht ht.1, hL ▸ hm ht ⟨hle, le_rfl⟩ ht.2⟩
  · have := intermediate_value_Icc hle hcont
    rwa [h0, hL] at this

/-- `r_0^ω` is the identity on `[0, 𝔏(ω)]` for `ω ∈ Ω` (the arc-length normalization
`∑_e c_e |∂_t b_t(e)| = 1` almost everywhere). -/
theorem crossOrbit_rParam_zero (hD : IsVarParam P Ga Gb D) (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {ω : Config} (hω : ω ∈ Ω) {t : ℝ} (ht : t ∈ Icc 0 (D.L ω)) :
    rParam D.L D.b ω 0 t = t := by
  have hd := hD.family.deriv_measurable
  have hp := hΩ.path ω hω
  have h1 := crossGood_ae_speedSum (L := D.L) (B := D.b) (τ := D.τ) (σ := D.σ)
    (Ba := fun ω => D.b ω 0) (Bb := fun ω => D.b ω (D.L ω)) hd hp
  have h2 : ∀ᵐ x ∂volume, x ∈ Ioo 0 (D.L ω) → mShift D.b ω 0 x = 1 := by
    rw [← ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [h1] with x hx
    rw [crossGood_mShift_zero]
    exact hx
  unfold rParam
  rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo,
    setIntegral_congr_ae measurableSet_Ioo (g := fun _ => (1 : ℝ)) (by
      filter_upwards [h2] with x hx hxm
      exact hx ⟨hxm.1, hxm.2.trans_le ht.2⟩)]
  simp [ht.1]

/-- `r_w^{θ_z ω} ∘ r_z^ω = r_{z+w}^ω` on `(0, 𝔏(ω))`, for `ω ∈ Ω`. -/
theorem crossOrbit_rParam_comp (hD : IsVarParam P Ga Gb D) (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {ω : Config} (hω : ω ∈ Ω) (z w : Vertex) {t : ℝ} (ht : t ∈ Ioo 0 (D.L ω)) :
    rParam D.L D.b (latticeShift z ω) w (rParam D.L D.b ω z t) = rParam D.L D.b ω (z + w) t := by
  have hd := hD.family.deriv_measurable
  have hω' : latticeShift z ω ∈ Ω := (hΩ.invariant z ω).2 hω
  have hp := hΩ.path ω hω
  have hp' := hΩ.path _ hω'
  have hlen := hΩ.param_length ω hω z
  have himg := crossOrbit_rParam_image hD hΩ hω z
  have hcov := hΩ.cocycle_covariant ω hω z
  exact crossOrbit_rParam_comp_aux (Ga := Ga) (Gb := Gb) (τ := D.τ) (σ := D.σ)
    (Ba := fun ω => D.b ω 0) (Bb := fun ω => D.b ω (D.L ω)) hd w hp hp' hlen himg
    (crossOrbit_ae_mShift_comp (Ga := Ga) (Gb := Gb) (τ := D.τ) (σ := D.σ)
      (Ba := fun ω => D.b ω 0) (Bb := fun ω => D.b ω (D.L ω)) hd w hp hp' hcov hlen himg) ht

end Composition

/-! ### The orbit bookkeeping at a state with the translated profile law along the orbit -/

section Orbit

variable {P : Measure Config} {Gm Ga Gb : Config → Vertex → Ray} {D : VarData} {G : ContourField}
  {Ω : Set Config}

theorem crossOrbit_corner_sub (q z : Vertex) (k : Fin 4) : corner (q - z) k = corner q k - z := by
  simp only [corner]
  abel

/-- The `n`-th iterate of the successor is the crossing `crossAt D ξ (-n)`. -/
theorem crossOrbit_iterate_successor (ξ : CrossState D) (n : ℕ) :
    (crossingSuccessor D.L D.b)^[n] ξ = crossAt D ξ (-(n : ℤ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    have h : crossAt D ξ (-((n + 1 : ℕ) : ℤ)) = crossAt D (crossAt D ξ (-(n : ℤ))) (-1) := by
      rw [← crossAt_add]
      congr 1
      push_cast
      ring
    rw [h, crossAt_neg_one]

/-- The crossings of a state seen from `z` (through an increasing change of values) are those of the state moved by
`-z`: the covariance of the successor and predecessor along the whole level curve. -/
theorem crossOrbit_crossAt_cov {η ζ : CrossState D} {φ : ℝ → ℝ} (hφ : StrictMono φ) (z : Vertex)
    (hf : ∀ x, Profile D.b ζ.ω ζ.t x = φ (Profile D.b η.ω η.t (x + z)))
    (hs : ζ.s = φ η.s) (hq : η.q = ζ.q + z) (hi : η.i = ζ.i) (k : ℤ) :
    (crossAt D ζ k).q = (crossAt D η k).q - z ∧ (crossAt D ζ k).i = (crossAt D η k).i := by
  induction k using Int.induction_on with
  | zero => exact ⟨by simp [hq], by simp [hi]⟩
  | succ k ih =>
    have hq' : (crossAt D η k).q = (crossAt D ζ k).q + z := by rw [ih.1]; abel
    have hc := crossingPredecessor_cov (L := D.L) (B := D.b) (ξ := crossAt D η k)
      (ξ' := crossAt D ζ k) hφ z
      (by rw [crossAt_ω, crossAt_ω, crossAt_t, crossAt_t]; exact hf)
      (by rw [crossAt_s, crossAt_s]; exact hs) hq' ih.2.symm
    have e1 : ∀ ζ' : CrossState D, crossAt D ζ' ((k : ℤ) + 1) =
        crossingPredecessor D.L D.b (crossAt D ζ' k) := fun ζ' => by
      rw [add_comm, crossAt_add, crossAt_one]
    rw [e1, e1]
    exact hc
  | pred k ih =>
    have hq' : (crossAt D η (-(k : ℤ))).q = (crossAt D ζ (-(k : ℤ))).q + z := by rw [ih.1]; abel
    have hc := crossingSuccessor_cov (L := D.L) (B := D.b) (ξ := crossAt D η (-(k : ℤ)))
      (ξ' := crossAt D ζ (-(k : ℤ))) hφ z
      (by rw [crossAt_ω, crossAt_ω, crossAt_t, crossAt_t]; exact hf)
      (by rw [crossAt_s, crossAt_s]; exact hs) hq' ih.2.symm
    have e1 : ∀ ζ' : CrossState D, crossAt D ζ' (-(k : ℤ) - 1) =
        crossingSuccessor D.L D.b (crossAt D ζ' (-(k : ℤ))) := fun ζ' => by
      rw [sub_eq_add_neg, add_comm, crossAt_add, crossAt_neg_one]
    rw [e1, e1]
    exact hc

/-- The orbit bookkeeping of the backward iterates at a reference state of `{ω ∈ Ω}` along whose backward orbit the
translated profile law holds. -/
theorem crossOrbit_orbit (hD : IsVarParam P Ga Gb D) (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {ξ : CrossState D} (hq : ξ.q = 0) (hω : ξ.ω ∈ Ω)
    (hG : ∀ n : ℕ, Cur.TransAt D.L D.b (crossingSuccessor D.L D.b ((crossBack D)^[n] ξ)).q
      ((crossBack D)^[n] ξ).ω ((crossBack D)^[n] ξ).t) (n : ℕ) :
    ((crossBack D)^[n] ξ).q = 0 ∧
      ((crossBack D)^[n] ξ).ω = latticeShift (zPos D ξ (-(n : ℤ))) ξ.ω ∧
        ((crossBack D)^[n] ξ).t = rParam D.L D.b ξ.ω (zPos D ξ (-(n : ℤ))) ξ.t ∧
          ∀ k : ℤ,
            xMinus D ((crossBack D)^[n] ξ) k = xMinus D ξ (k - (n : ℤ)) - zPos D ξ (-(n : ℤ)) ∧
              xPlus D ((crossBack D)^[n] ξ) k = xPlus D ξ (k - (n : ℤ)) - zPos D ξ (-(n : ℤ)) := by
  have hoc : ∀ n : ℕ, ((crossBack D)^[n] ξ).q = 0 ∧
      ((crossBack D)^[n] ξ).i = ((crossingSuccessor D.L D.b)^[n] ξ).i ∧
      SeenFrom ((crossingSuccessor D.L D.b)^[n] ξ) ((crossBack D)^[n] ξ)
        ((crossingSuccessor D.L D.b)^[n] ξ).q :=
    orbit_edge_corr (crossingSuccessor D.L D.b) (translatedSuccessor D.L D.b)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun ζ => (crossingSuccessor D.L D.b ζ).outgoing)
      crossingSuccessor_cov (fun _ h => translatedSuccessor_of h) ξ hq hG
  have hz : ∀ n : ℕ, zPos D ξ (-(n : ℤ)) = ((crossingSuccessor D.L D.b)^[n] ξ).q := by
    intro n
    rw [zPos, hq, sub_zero, crossOrbit_iterate_successor]
  have hωt : ∀ n : ℕ, ((crossBack D)^[n] ξ).ω =
        latticeShift ((crossingSuccessor D.L D.b)^[n] ξ).q ξ.ω ∧
      ((crossBack D)^[n] ξ).t = rParam D.L D.b ξ.ω ((crossingSuccessor D.L D.b)^[n] ξ).q ξ.t := by
    intro n
    induction n with
    | zero =>
      simp only [Function.iterate_zero, id_eq]
      rw [hq, latticeShift_zero]
      exact ⟨rfl, (crossOrbit_rParam_zero hD hΩ hω ⟨ξ.time_window.1.le, ξ.time_window.2.le⟩).symm⟩
    | succ n ih =>
      obtain ⟨hq0, hi, φ, hφ, hf, hs⟩ := hoc n
      have hFq : (crossingSuccessor D.L D.b ((crossBack D)^[n] ξ)).q =
          (crossingSuccessor D.L D.b ((crossingSuccessor D.L D.b)^[n] ξ)).q -
            ((crossingSuccessor D.L D.b)^[n] ξ).q :=
        (crossingSuccessor_cov hφ _ hf hs (by rw [hq0, zero_add]) hi.symm).1
      have hT : (crossBack D)^[n + 1] ξ = translateState
          (crossingSuccessor D.L D.b ((crossBack D)^[n] ξ)).q ((crossBack D)^[n] ξ)
          (crossingSuccessor D.L D.b ((crossBack D)^[n] ξ)).i (hG n)
          (crossingSuccessor D.L D.b ((crossBack D)^[n] ξ)).outgoing := by
        rw [Function.iterate_succ_apply']
        exact translatedSuccessor_of (hG n)
      rw [hT, Function.iterate_succ_apply']
      refine ⟨?_, ?_⟩
      · show latticeShift (crossingSuccessor D.L D.b ((crossBack D)^[n] ξ)).q
          ((crossBack D)^[n] ξ).ω = _
        rw [ih.1, hFq, latticeShift_latticeShift]
        congr 1
        abel
      · show rParam D.L D.b ((crossBack D)^[n] ξ).ω
          (crossingSuccessor D.L D.b ((crossBack D)^[n] ξ)).q ((crossBack D)^[n] ξ).t = _
        rw [ih.1, ih.2, hFq, crossOrbit_rParam_comp hD hΩ hω _ _ ξ.time_window]
        congr 1
        abel
  refine ⟨(hoc n).1, ?_, ?_, fun k => ?_⟩
  · rw [hz n]; exact (hωt n).1
  · rw [hz n]; exact (hωt n).2
  · obtain ⟨hq0, hi, φ, hφ, hf, hs⟩ := hoc n
    have hcov := crossOrbit_crossAt_cov hφ _ hf hs (by rw [hq0, zero_add]) hi.symm k
    have hη : crossAt D ((crossingSuccessor D.L D.b)^[n] ξ) k = crossAt D ξ (k - (n : ℤ)) := by
      rw [crossOrbit_iterate_successor, ← crossAt_add]
      congr 1
    rw [hη] at hcov
    refine ⟨?_, ?_⟩
    · simp only [xMinus]
      rw [hcov.1, hcov.2, crossOrbit_corner_sub, hz n]
    · simp only [xPlus]
      rw [hcov.1, hcov.2, crossOrbit_corner_sub, hz n]

end Orbit

/-! ### The translated profile law holds along the whole backward orbit, almost surely -/

section Ae

variable {P : Measure Config} {Gm Ga Gb : Config → Vertex → Ray} {D : VarData} {G : ContourField}
  {Ω : Set Config}

/-- Almost surely for the current, the translated profile law holds at the successor cell along the whole backward
orbit `((S⁻¹)^n χ)_n` (the current is invariant under the translated successor and the law holds almost surely for
the level measure, for each of the countably many cells). -/
theorem crossOrbit_ae_transAt [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (hD : IsVarParam P Ga Gb D) :
    ∀ᵐ ξ ∂(currentMeasure P D.L D.b), ∀ n : ℕ,
      Cur.TransAt D.L D.b (crossingSuccessor D.L D.b ((crossBack D)^[n] ξ)).q
        ((crossBack D)^[n] ξ).ω ((crossBack D)^[n] ξ).t := by
  have hfam := hD.family
  have hpath := hD.path
  have hd := hfam.deriv_measurable
  have hL := hfam.length_measurable
  have hshift := measurePreserving_markedShift P hP hfam hpath
  have hS := measurePreserving_translatedSuccessor P hP hfam hpath hshift
  have hproj : Measurable (fun ξ : CrossState D => (ξ.ω, (ξ.t, ξ.s))) :=
    coord_measurable.fst.prodMk (coord_measurable.snd.fst.prodMk coord_measurable.snd.snd.fst)
  have h1 : ∀ᵐ p ∂levelMeasure P D.L, ∀ z : Vertex, Cur.TransAt D.L D.b z p.1 p.2.1 :=
    ae_all_iff.2 fun z => Cur.ae_levelMeasure_transAt P hP hfam hpath z
  have h2 := ae_of_ae_map hproj.aemeasurable ((currentMeasure_map_ac P hd hL).ae_le h1)
  have h0 : ∀ᵐ ξ ∂(currentMeasure P D.L D.b),
      Cur.TransAt D.L D.b (crossingSuccessor D.L D.b ξ).q ξ.ω ξ.t := by
    filter_upwards [h2] with ξ h using h _
  exact ae_all_iff.2 fun n => (hS.iterate n).quasiMeasurePreserving.ae h0

end Ae

/-- The `S`-orbit
bookkeeping for the backward iterates. -/
theorem ae_crossBack_iterate_orbit_route (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P)
    {Gm Ga Gb : Config → Vertex → Ray}
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    (u : Plane) :
    ∀ᵐ ξ ∂(plusMeasure P D Ω u), ∀ n : ℕ,
      ((crossBack D)^[n] ξ).q = 0 ∧
        ((crossBack D)^[n] ξ).ω = latticeShift (zPos D ξ (-(n : ℤ))) ξ.ω ∧
          ((crossBack D)^[n] ξ).t = rParam D.L D.b ξ.ω (zPos D ξ (-(n : ℤ))) ξ.t ∧
            ∀ k : ℤ,
              xMinus D ((crossBack D)^[n] ξ) k = xMinus D ξ (k - (n : ℤ)) - zPos D ξ (-(n : ℤ)) ∧
                xPlus D ((crossBack D)^[n] ξ) k = xPlus D ξ (k - (n : ℤ)) - zPos D ξ (-(n : ℤ)) := by
  have hac : plusMeasure P D Ω u ≪ crossMeasure P D Ω := cond_absolutelyContinuous
  have hmeas := (measurableSet_crossSet_plusSet_route hD hΩ u).1
  have h1 : ∀ᵐ ξ ∂(crossMeasure P D Ω), ∀ n : ℕ,
      Cur.TransAt D.L D.b (crossingSuccessor D.L D.b ((crossBack D)^[n] ξ)).q
        ((crossBack D)^[n] ξ).ω ((crossBack D)^[n] ξ).t :=
    ae_restrict_of_ae (crossOrbit_ae_transAt hP hD)
  have h2 : ∀ᵐ ξ ∂(crossMeasure P D Ω), ξ ∈ crossSet D Ω := ae_restrict_mem hmeas
  filter_upwards [hac.ae_le h1, hac.ae_le h2] with ξ hξ hmem n
  exact crossOrbit_orbit hD hΩ hmem.1 hmem.2.1 hξ n

end AhlbergHoffman.A2.PartE
