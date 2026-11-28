/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartE.Core
public import AhlbergHoffman.A2.PartB.CornerFlux.Phase
public import AhlbergHoffman.Infra.Shape.Radial

/-!
# The chord bound and the algebra of the recurrent bound

Bounds for the second step of the gap-emptiness theorem.

* `abs_chord_le_route`: for a crossing state `χ ∈ Σ_cross` and two crossings `m`, `n`,
  `|(b_{t^+} - b_{t^-})(x̃_n^-, x̃_m^-)| ≤ 2 max (T_ω(x̃_m^-, x̃_m^+), T_ω(x̃_n^-, x̃_n^+))`. If `t ∈ K(ω)` then
  `t^+ = t^- = t`; otherwise `t` lies in a gap `(l, r)` of `K(ω)`, the profile is the chord slope there
  (`PartB.CornerFlux.profile_eq_chord`), and the crossing condition at the two crossings bounds the numbers
  `(r - l)(a_t(x̃_k^-) - s)` between `0` and `2 T_k`.
* `abs_recurrent_bound_le_route`: the recurrent bound from the chord bound by additivity of the cocycles and domination.
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology

namespace AhlbergHoffman.A2.PartE

open PartB.CornerFlux PartB.CornerFlux.Contour PartD

section Chord

variable {D : VarData} {Ga Gb : Config → Vertex → Ray}

/-- The closed parameter set `K(ω)` is the closure of the parameters of the interior rays. -/
private theorem driftChord_nodes_eq {ω : Config}
    (hp : VariationPath ω Ga Gb (D.L ω) (D.b ω) (D.τ ω) (D.σ ω) (D.b ω 0) (D.b ω (D.L ω))) :
    D.nodes ω = closure (range (D.τ ω)) := by
  refine le_antisymm (closure_minimal ?_ isClosed_closure) (closure_mono ?_)
  · intro x hx
    rcases hx with rfl | rfl | hx
    · exact hp.lower_param_mem
    · exact hp.upper_param_mem
    · exact subset_closure hx
  · intro x hx
    exact mem_insert_of_mem _ (mem_insert_of_mem _ hx)

private theorem driftChord_sideTime_false (ξ : CrossState D) :
    sideTime D ξ false = D.tUpper ξ.ω ξ.t (Ioo_subset_Icc_self ξ.time_window) := rfl

private theorem driftChord_sideTime_true (ξ : CrossState D) :
    sideTime D ξ true = D.tLower ξ.ω ξ.t (Ioo_subset_Icc_self ξ.time_window) := rfl

/-- The nearest parameters `t^∓` lie in `[0, 𝔏(ω)]`. -/
private theorem driftChord_sideTime_mem_Icc (ξ : CrossState D) (σ : Bool) :
    sideTime D ξ σ ∈ Icc 0 (D.L ξ.ω) := by
  have ht : ξ.t ∈ Icc 0 (D.L ξ.ω) := Ioo_subset_Icc_self ξ.time_window
  cases σ
  · rw [driftChord_sideTime_false]
    have h := (D.tUpper_mem ξ.ω ht).2
    exact ⟨ht.1.trans h.1, h.2⟩
  · rw [driftChord_sideTime_true]
    have h0 : (0 : ℝ) ≤ D.tLower ξ.ω ξ.t ht :=
      D.le_tLower ξ.ω ht ⟨D.zero_mem_nodes ξ.ω, le_rfl, ht.1⟩
    exact ⟨h0, (D.tLower_le_self ξ.ω ht).trans ht.2⟩

/-- The chord identity in the gap `(l, r)` of `K(ω)`: `(b_r - b_l)(x, y) = (r - l)(a_t(y) - a_t(x))`. -/
private theorem driftChord_chord {ω : Config}
    (hp : VariationPath ω Ga Gb (D.L ω) (D.b ω) (D.τ ω) (D.σ ω) (D.b ω 0) (D.b ω (D.L ω)))
    {l r t : ℝ} (hl : l ∈ closure (range (D.τ ω))) (hr : r ∈ closure (range (D.τ ω)))
    (hlt : l < t) (htr : t < r) (hempty : Ioo l r ∩ closure (range (D.τ ω)) = ∅) (x y : Vertex) :
    D.b ω r x y - D.b ω l x y = (r - l) * (Profile D.b ω t y - Profile D.b ω t x) := by
  have hlI : l ∈ Icc 0 (D.L ω) := hp.params_bounded hl
  have hrI : r ∈ Icc 0 (D.L ω) := hp.params_bounded hr
  have hch := profile_eq_chord hp hl hr hlt htr hempty
  have hy : Profile D.b ω t y = (D.b ω r 0 y - D.b ω l 0 y) / (r - l) := hch y
  have hx : Profile D.b ω t x = (D.b ω r 0 x - D.b ω l 0 x) / (r - l) := hch x
  have hne : r - l ≠ 0 := (sub_pos.2 (hlt.trans htr)).ne'
  rw [hy, hx, hp.coordinate_eq_sub hrI x y, hp.coordinate_eq_sub hlI x y]
  field_simp
  ring

/-- **The chord bound** between two crossings, for a state whose environment carries a variation path. -/
private theorem driftChord_abs_le (ξ : CrossState D) {Ω : Set Config} (hΩ : ξ.ω ∈ Ω)
    (hpath : ∀ ω ∈ Ω,
      VariationPath ω Ga Gb (D.L ω) (D.b ω) (D.τ ω) (D.σ ω) (D.b ω 0) (D.b ω (D.L ω)))
    (m n : ℤ) :
    |D.b ξ.ω (sideTime D ξ false) (xMinus D ξ n) (xMinus D ξ m) -
        D.b ξ.ω (sideTime D ξ true) (xMinus D ξ n) (xMinus D ξ m)| ≤
      2 * max (passageTime ξ.ω (xMinus D ξ m) (xPlus D ξ m) : ℝ)
        (passageTime ξ.ω (xMinus D ξ n) (xPlus D ξ n) : ℝ) := by
  have hp := hpath ξ.ω hΩ
  have ht : ξ.t ∈ Icc 0 (D.L ξ.ω) := Ioo_subset_Icc_self ξ.time_window
  have hnodes := driftChord_nodes_eq hp
  have hTm : (0 : ℝ) ≤ (passageTime ξ.ω (xMinus D ξ m) (xPlus D ξ m) : ℝ) := NNReal.coe_nonneg _
  have hTn : (0 : ℝ) ≤ (passageTime ξ.ω (xMinus D ξ n) (xPlus D ξ n) : ℝ) := NNReal.coe_nonneg _
  have hTmax : (0 : ℝ) ≤ max (passageTime ξ.ω (xMinus D ξ m) (xPlus D ξ m) : ℝ)
      (passageTime ξ.ω (xMinus D ξ n) (xPlus D ξ n) : ℝ) := hTm.trans (le_max_left _ _)
  by_cases htK : ξ.t ∈ D.nodes ξ.ω
  · have hl : D.tLower ξ.ω ξ.t ht = ξ.t :=
      le_antisymm (D.tLower_le_self ξ.ω ht) (D.le_tLower ξ.ω ht ⟨htK, ht.1, le_rfl⟩)
    have hr : D.tUpper ξ.ω ξ.t ht = ξ.t :=
      le_antisymm (D.tUpper_le ξ.ω ht ⟨htK, le_rfl, ht.2⟩) (D.self_le_tUpper ξ.ω ht)
    rw [driftChord_sideTime_false, driftChord_sideTime_true, hl, hr, sub_self, abs_zero]
    linarith only [hTmax]
  · set l := D.tLower ξ.ω ξ.t ht with hldef
    set r := D.tUpper ξ.ω ξ.t ht with hrdef
    have hlK : l ∈ D.nodes ξ.ω := (D.tLower_mem ξ.ω ht).1
    have hrK : r ∈ D.nodes ξ.ω := (D.tUpper_mem ξ.ω ht).1
    have hlt : l < ξ.t := lt_of_le_of_ne (D.tLower_le_self ξ.ω ht) (fun h => htK (by rw [← h]; exact hlK))
    have htr : ξ.t < r := lt_of_le_of_ne (D.self_le_tUpper ξ.ω ht) (fun h => htK (by rw [h]; exact hrK))
    have hempty : Ioo l r ∩ closure (range (D.τ ξ.ω)) = ∅ := by
      refine eq_empty_iff_forall_notMem.2 fun ρ hρ => ?_
      have hρK : ρ ∈ D.nodes ξ.ω := by rw [hnodes]; exact hρ.2
      have hρI : ρ ∈ Icc 0 (D.L ξ.ω) := hp.params_bounded hρ.2
      rcases le_total ρ ξ.t with h | h
      · exact absurd (D.le_tLower ξ.ω ht ⟨hρK, hρI.1, h⟩) (not_le.2 hρ.1.1)
      · exact absurd (D.tUpper_le ξ.ω ht ⟨hρK, h, hρI.2⟩) (not_le.2 hρ.1.2)
    have hlK' : l ∈ closure (range (D.τ ξ.ω)) := by rw [← hnodes]; exact hlK
    have hrK' : r ∈ closure (range (D.τ ξ.ω)) := by rw [← hnodes]; exact hrK
    have hlI : l ∈ Icc 0 (D.L ξ.ω) := hp.params_bounded hlK'
    have hrI : r ∈ Icc 0 (D.L ξ.ω) := hp.params_bounded hrK'
    have hΔ : 0 < r - l := sub_pos.2 (hlt.trans htr)
    have hchord := driftChord_chord hp hlK' hrK' hlt htr hempty
    rw [driftChord_sideTime_false, driftChord_sideTime_true]
    -- the numbers `α_k = (r - l)(a_t(x̃_k^-) - s)` lie in `(0, 2 T_k)`
    have key : ∀ k : ℤ, 0 < (r - l) * (Profile D.b ξ.ω ξ.t (xMinus D ξ k) - ξ.s) ∧
        (r - l) * (Profile D.b ξ.ω ξ.t (xMinus D ξ k) - ξ.s) <
          2 * (passageTime ξ.ω (xMinus D ξ k) (xPlus D ξ k) : ℝ) := by
      intro k
      obtain ⟨h1, h2⟩ := profile_xPlus_lt_lt_xMinus ξ k
      refine ⟨mul_pos hΔ (sub_pos.2 h2), ?_⟩
      have e := hchord (xPlus D ξ k) (xMinus D ξ k)
      have d1 := hp.dominated r hrI (xPlus D ξ k) (xMinus D ξ k)
      have d2 := hp.dominated l hlI (xPlus D ξ k) (xMinus D ξ k)
      have hsymm : passageTime ξ.ω (xPlus D ξ k) (xMinus D ξ k) =
          passageTime ξ.ω (xMinus D ξ k) (xPlus D ξ k) := Shape.passageTime_symm _ _ _
      rw [hsymm] at d1 d2
      have h3 : (r - l) * (Profile D.b ξ.ω ξ.t (xMinus D ξ k) - ξ.s) <
          (r - l) * (Profile D.b ξ.ω ξ.t (xMinus D ξ k) - Profile D.b ξ.ω ξ.t (xPlus D ξ k)) :=
        mul_lt_mul_of_pos_left (by linarith only [h1]) hΔ
      have h4 := le_abs_self (D.b ξ.ω r (xPlus D ξ k) (xMinus D ξ k))
      have h5 := neg_abs_le (D.b ξ.ω l (xPlus D ξ k) (xMinus D ξ k))
      linarith only [e, d1, d2, h3, h4, h5]
    have e := hchord (xMinus D ξ n) (xMinus D ξ m)
    obtain ⟨hm1, hm2⟩ := key m
    obtain ⟨hn1, hn2⟩ := key n
    have hmax1 := le_max_left (passageTime ξ.ω (xMinus D ξ m) (xPlus D ξ m) : ℝ)
      (passageTime ξ.ω (xMinus D ξ n) (xPlus D ξ n) : ℝ)
    have hmax2 := le_max_right (passageTime ξ.ω (xMinus D ξ m) (xPlus D ξ m) : ℝ)
      (passageTime ξ.ω (xMinus D ξ n) (xPlus D ξ n) : ℝ)
    have e2 : D.b ξ.ω r (xMinus D ξ n) (xMinus D ξ m) - D.b ξ.ω l (xMinus D ξ n) (xMinus D ξ m) =
        (r - l) * (Profile D.b ξ.ω ξ.t (xMinus D ξ m) - ξ.s) -
          (r - l) * (Profile D.b ξ.ω ξ.t (xMinus D ξ n) - ξ.s) := by
      rw [e]; ring
    rw [e2, abs_le]
    constructor <;> linarith only [hm1, hm2, hn1, hn2, hmax1, hmax2]

end Chord

/-- **The chord bound between the two nearest parameters:** for a crossing state `χ ∈ Σ_cross` and
any two crossings `m`, `n`, `|(b_{t^+} - b_{t^-})(x̃_n^-, x̃_m^-)| ≤ 2 max(T_ω(x̃_m^-, x̃_m^+), T_ω(x̃_n^-,
x̃_n^+))`. -/
theorem abs_chord_le_route (P : Measure Config) [IsProbabilityMeasure P]
    {Gm Ga Gb : Config → Vertex → Ray} {D : VarData} {G : ContourField} {Ω : Set Config}
    (hΩ : IsContourEvent P Gm Ga Gb D G Ω) {ξ : CrossState D} (hξ : ξ ∈ crossSet D Ω) (m n : ℤ) :
    |D.b ξ.ω (sideTime D ξ false) (xMinus D ξ n) (xMinus D ξ m) -
        D.b ξ.ω (sideTime D ξ true) (xMinus D ξ n) (xMinus D ξ m)| ≤
      2 * max (passageTime ξ.ω (xMinus D ξ m) (xPlus D ξ m) : ℝ)
        (passageTime ξ.ω (xMinus D ξ n) (xPlus D ξ n) : ℝ) :=
  driftChord_abs_le ξ hξ.2.1 hΩ.path m n

/-- **The algebra of the recurrent bound** for a crossing state `χ ∈ Σ_cross`, a
crossing index `N`, and `M ∈ ℝ` with `T_ω(x̃_0^-, x̃_0^+) ≤ M`, `T_ω(x̃_{-N}^-, x̃_{-N}^+) ≤ M` and
`|(B_a - b_{t^+})(x̃_0^-, x̃_{-N}^-)| ≤ 1`: then `|(B_a - b_{t^+})(x̃_0^-, x̃_{-N}^-)| ≤ 4M + 1` and
`|(B_a - b_{t^-})(x̃_0^-, x̃_{-N}^+)| ≤ 4M + 1`. -/
theorem abs_recurrent_bound_le_route (P : Measure Config) [IsProbabilityMeasure P]
    {Gm Ga Gb : Config → Vertex → Ray} {D : VarData} {G : ContourField} {Ω : Set Config}
    (hΩ : IsContourEvent P Gm Ga Gb D G Ω) {ξ : CrossState D} (hξ : ξ ∈ crossSet D Ω) (N : ℕ)
    {M : ℝ} (h0 : (passageTime ξ.ω (xMinus D ξ 0) (xPlus D ξ 0) : ℝ) ≤ M)
    (hN : (passageTime ξ.ω (xMinus D ξ (-(N : ℤ))) (xPlus D ξ (-(N : ℤ))) : ℝ) ≤ M)
    (hdef : |D.b ξ.ω 0 (xMinus D ξ 0) (xMinus D ξ (-(N : ℤ))) -
        D.b ξ.ω (sideTime D ξ false) (xMinus D ξ 0) (xMinus D ξ (-(N : ℤ)))| ≤ 1) :
    |D.b ξ.ω 0 (xMinus D ξ 0) (xMinus D ξ (-(N : ℤ))) -
        D.b ξ.ω (sideTime D ξ false) (xMinus D ξ 0) (xMinus D ξ (-(N : ℤ)))| ≤ 4 * M + 1 ∧
      |D.b ξ.ω 0 (xMinus D ξ 0) (xPlus D ξ (-(N : ℤ))) -
          D.b ξ.ω (sideTime D ξ true) (xMinus D ξ 0) (xPlus D ξ (-(N : ℤ)))| ≤ 4 * M + 1 := by
  have hp := hΩ.path ξ.ω hξ.2.1
  have hT0 : (0 : ℝ) ≤ (passageTime ξ.ω (xMinus D ξ 0) (xPlus D ξ 0) : ℝ) := NNReal.coe_nonneg _
  have hTN : (0 : ℝ) ≤ (passageTime ξ.ω (xMinus D ξ (-(N : ℤ))) (xPlus D ξ (-(N : ℤ))) : ℝ) :=
    NNReal.coe_nonneg _
  have hM : 0 ≤ M := hT0.trans h0
  refine ⟨by linarith only [hdef, hM], ?_⟩
  -- the chord bound with `n = 0`, `m = -N`
  have hc := driftChord_abs_le ξ hξ.2.1 hΩ.path (-(N : ℤ)) 0
  have hc' : |D.b ξ.ω (sideTime D ξ false) (xMinus D ξ 0) (xMinus D ξ (-(N : ℤ))) -
      D.b ξ.ω (sideTime D ξ true) (xMinus D ξ 0) (xMinus D ξ (-(N : ℤ)))| ≤ 2 * M := by
    refine hc.trans ?_
    have : max (passageTime ξ.ω (xMinus D ξ (-(N : ℤ))) (xPlus D ξ (-(N : ℤ))) : ℝ)
        (passageTime ξ.ω (xMinus D ξ 0) (xPlus D ξ 0) : ℝ) ≤ M := max_le hN h0
    linarith only [this]
  have h0I : (0 : ℝ) ∈ Icc 0 (D.L ξ.ω) := ⟨le_rfl, hp.length_pos.le⟩
  have hlI := driftChord_sideTime_mem_Icc ξ true
  have hadd0 := hp.additive 0 h0I (xMinus D ξ 0) (xMinus D ξ (-(N : ℤ))) (xPlus D ξ (-(N : ℤ)))
  have haddl := hp.additive _ hlI (xMinus D ξ 0) (xMinus D ξ (-(N : ℤ))) (xPlus D ξ (-(N : ℤ)))
  have hd0 := hp.dominated 0 h0I (xMinus D ξ (-(N : ℤ))) (xPlus D ξ (-(N : ℤ)))
  have hdl := hp.dominated _ hlI (xMinus D ξ (-(N : ℤ))) (xPlus D ξ (-(N : ℤ)))
  rw [abs_le] at hdef hc' hd0 hdl ⊢
  constructor <;> linarith only [hdef.1, hdef.2, hc'.1, hc'.2, hd0.1, hd0.2, hdl.1, hdl.2, hadd0, haddl, hN]

end AhlbergHoffman.A2.PartE
