/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.VarParam.VarParamBChain

/-!
# Extension of the Lipschitz estimate from the values of `V_ρ` to `[0, 𝔏_ρ]`

The estimate `∑_e c_e |b_{ρ,t}(e) - b_{ρ,s}(e)| ≤ |t - s|` holds on the
values of the variation function, passes to the closure `K_ρ` by continuity, and to the gaps by affine
interpolation. The same extension carries additivity and domination by `T`. The statements are about an abstract
family of cocycles `b` and sets `S ⊆ K ⊆ cl S`.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux

namespace VarParamAux

section Nodes

variable {K : Set ℝ} {L : ℝ}

/-- The nodes of a closed set containing `0` and `L` that are nearest to `u ∈ [0, L]`. -/
theorem exists_nearest_nodes (hK : IsClosed K) (h0 : 0 ∈ K) (hL : L ∈ K) {u : ℝ} (hu : u ∈ Icc 0 L) :
    ∃ l r : ℝ, l ∈ K ∧ r ∈ K ∧ l ≤ u ∧ u ≤ r ∧ Ioo l r ∩ K = ∅ ∧ (∀ k ∈ K, k ≤ u → k ≤ l) ∧
      (∀ k ∈ K, u ≤ k → r ≤ k) := by
  have hS₁c : IsClosed (K ∩ Iic u) := hK.inter isClosed_Iic
  have hS₂c : IsClosed (K ∩ Ici u) := hK.inter isClosed_Ici
  have hS₁n : (K ∩ Iic u).Nonempty := ⟨0, h0, hu.1⟩
  have hS₂n : (K ∩ Ici u).Nonempty := ⟨L, hL, hu.2⟩
  have hS₁b : BddAbove (K ∩ Iic u) := ⟨u, fun k hk => hk.2⟩
  have hS₂b : BddBelow (K ∩ Ici u) := ⟨u, fun k hk => hk.2⟩
  have hl := hS₁c.csSup_mem hS₁n hS₁b
  have hr := hS₂c.csInf_mem hS₂n hS₂b
  have hmaxl : ∀ k ∈ K, k ≤ u → k ≤ sSup (K ∩ Iic u) := fun k hk hku => le_csSup hS₁b ⟨hk, hku⟩
  have hminr : ∀ k ∈ K, u ≤ k → sInf (K ∩ Ici u) ≤ k := fun k hk hku => csInf_le hS₂b ⟨hk, hku⟩
  refine ⟨sSup (K ∩ Iic u), sInf (K ∩ Ici u), hl.1, hr.1, hl.2, hr.2, ?_, hmaxl, hminr⟩
  refine eq_empty_iff_forall_notMem.2 fun k hk => ?_
  rcases le_total k u with h | h
  · exact absurd (hmaxl k hk.2 h) (not_le.2 hk.1.1)
  · exact absurd (hminr k hk.2 h) (not_le.2 hk.1.2)

/-- A pseudo-distance on `[0, L]` that is bounded by `|t - s|` on the nodes and on the gaps is bounded by
`|t - s|` on `[0, L]`. -/
theorem ext_bound (hK : IsClosed K) (h0 : 0 ∈ K) (hL : L ∈ K) (d : ℝ → ℝ → ℝ≥0∞)
    (hcomm : ∀ x y, d x y = d y x) (htri : ∀ x y z, d x z ≤ d x y + d y z)
    (hKb : ∀ s ∈ K, ∀ t ∈ K, d s t ≤ ENNReal.ofReal |t - s|)
    (hgap : ∀ l ∈ K, ∀ r ∈ K, l < r → Ioo l r ∩ K = ∅ → ∀ u ∈ Icc l r, ∀ v ∈ Icc l r,
      d u v ≤ ENNReal.ofReal |v - u|) :
    ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L, d s t ≤ ENNReal.ofReal |t - s| := by
  have hloc : ∀ u : ℝ, ∀ l r : ℝ, l ∈ K → r ∈ K → l ≤ u → u ≤ r → Ioo l r ∩ K = ∅ →
      ∀ v ∈ Icc l r, d u v ≤ ENNReal.ofReal |v - u| := by
    intro u l r hl hr hlu hur hE v hv
    rcases (hlu.trans hur).lt_or_eq with hlr | hlr
    · exact hgap l hl r hr hlr hE u ⟨hlu, hur⟩ v hv
    · have hul : u = l := le_antisymm (hlr ▸ hur) hlu
      have hvl : v = l := le_antisymm (hlr ▸ hv.2) hv.1
      have huK : u ∈ K := hul ▸ hl
      simpa only [hvl, hul, sub_self, abs_zero, ENNReal.ofReal_zero, nonpos_iff_eq_zero] using hKb u huK u huK
  have hmain : ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L, s ≤ t → d s t ≤ ENNReal.ofReal (t - s) := by
    intro s hs t ht hst
    obtain ⟨l, r, hl, hr, hlu, hur, hE, -, -⟩ := exists_nearest_nodes hK h0 hL hs
    by_cases hrt : r ≤ t
    · obtain ⟨l', r', hl', hr', hlu', hur', hE', hmax', -⟩ := exists_nearest_nodes hK h0 hL ht
      have hrl' : r ≤ l' := hmax' r hr hrt
      have h1 : d s r ≤ ENNReal.ofReal (r - s) := by
        have := hloc s l r hl hr hlu hur hE r ⟨hlu.trans hur, le_rfl⟩
        rwa [abs_of_nonneg (sub_nonneg.2 hur)] at this
      have h2 : d r l' ≤ ENNReal.ofReal (l' - r) := by
        have := hKb r hr l' hl'
        rwa [abs_of_nonneg (sub_nonneg.2 hrl')] at this
      have h3 : d l' t ≤ ENNReal.ofReal (t - l') := by
        have := hloc t l' r' hl' hr' hlu' hur' hE' l' ⟨le_rfl, hlu'.trans hur'⟩
        rw [hcomm, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hlu')] at this
        exact this
      calc d s t ≤ d s r + d r t := htri _ _ _
        _ ≤ d s r + (d r l' + d l' t) := by gcongr; exact htri _ _ _
        _ ≤ ENNReal.ofReal (r - s) + (ENNReal.ofReal (l' - r) + ENNReal.ofReal (t - l')) := by
          gcongr
        _ = ENNReal.ofReal (t - s) := by
          rw [← ENNReal.ofReal_add (sub_nonneg.2 hrl') (sub_nonneg.2 hlu'),
            ← ENNReal.ofReal_add (sub_nonneg.2 hur) (add_nonneg (sub_nonneg.2 hrl') (sub_nonneg.2 hlu'))]
          congr 1
          ring
    · push Not at hrt
      have := hloc s l r hl hr hlu hur hE t ⟨hlu.trans hst, hrt.le⟩
      rwa [abs_of_nonneg (sub_nonneg.2 hst)] at this
  intro s hs t ht
  rcases le_total s t with h | h
  · rw [abs_of_nonneg (sub_nonneg.2 h)]
    exact hmain s hs t ht h
  · rw [hcomm, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]
    exact hmain t ht s hs h

end Nodes

section Family

variable {b : ℝ → Cocycle} {S K : Set ℝ} {L : ℝ}

/-- The estimate passes from `S` to its closure by continuity. -/
theorem cocDist_le_on_closure (hSK : S ⊆ K) (hKS : K ⊆ closure S)
    (hcont : ∀ x y, ContinuousOn (fun t => b t x y) K)
    (hS : ∀ s ∈ S, ∀ t ∈ S, cocDist (b s) (b t) ≤ ENNReal.ofReal |t - s|) :
    ∀ s ∈ K, ∀ t ∈ K, cocDist (b s) (b t) ≤ ENNReal.ofReal |t - s| := by
  intro s hs t ht
  unfold cocDist
  refine ENNReal.summable.tsum_le_of_sum_le fun F => ?_
  have hnn : ∀ (p : ℝ × ℝ), 0 ≤ ∑ e ∈ F, edgeCoeff e * |edgeValue (b p.2) e - edgeValue (b p.1) e| :=
    fun p => Finset.sum_nonneg fun e _ => mul_nonneg (edgeCoeff_pos e).le (abs_nonneg _)
  have hconv : ∀ p : ℝ × ℝ, ∑ e ∈ F, ENNReal.ofReal (edgeCoeff e) *
      ENNReal.ofReal |edgeValue (b p.2) e - edgeValue (b p.1) e| =
        ENNReal.ofReal (∑ e ∈ F, edgeCoeff e * |edgeValue (b p.2) e - edgeValue (b p.1) e|) := by
    intro p
    rw [ENNReal.ofReal_sum_of_nonneg fun e _ => mul_nonneg (edgeCoeff_pos e).le (abs_nonneg _)]
    exact Finset.sum_congr rfl fun e _ => (ENNReal.ofReal_mul (edgeCoeff_pos e).le).symm
  have hreal : ∑ e ∈ F, edgeCoeff e * |edgeValue (b t) e - edgeValue (b s) e| ≤ |t - s| := by
    let φ : ℝ × ℝ → ℝ := fun p => ∑ e ∈ F, edgeCoeff e * |edgeValue (b p.2) e - edgeValue (b p.1) e|
    let ψ : ℝ × ℝ → ℝ := fun p => |p.2 - p.1|
    have hφS : ∀ p ∈ S ×ˢ S, φ p ≤ ψ p := by
      intro p hp
      have h1 : ENNReal.ofReal (φ p) ≤ ENNReal.ofReal (ψ p) := by
        calc ENNReal.ofReal (φ p) = ∑ e ∈ F, ENNReal.ofReal (edgeCoeff e) *
              ENNReal.ofReal |edgeValue (b p.2) e - edgeValue (b p.1) e| := (hconv p).symm
          _ ≤ ∑' e : EdgeIndex, ENNReal.ofReal (edgeCoeff e) *
              ENNReal.ofReal |edgeValue (b p.2) e - edgeValue (b p.1) e| := ENNReal.sum_le_tsum F
          _ ≤ ENNReal.ofReal (ψ p) := hS p.1 hp.1 p.2 hp.2
      exact (ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)).1 h1
    have hcφ : ContinuousOn φ (K ×ˢ K) := by
      refine continuousOn_finsetSum F fun e _ => ?_
      refine continuousOn_const.mul (continuous_abs.comp_continuousOn ?_)
      exact (((hcont e.1 (edgeHead e)).comp continuousOn_snd fun p hp => hp.2).sub
        ((hcont e.1 (edgeHead e)).comp continuousOn_fst fun p hp => hp.1))
    have hcψ : ContinuousOn ψ (K ×ˢ K) :=
      continuous_abs.comp_continuousOn (continuousOn_snd.sub continuousOn_fst)
    have hmem : (s, t) ∈ closure (S ×ˢ S) := by
      rw [closure_prod_eq]
      exact ⟨hKS hs, hKS ht⟩
    exact ContinuousWithinAt.closure_le hmem
      ((hcφ (s, t) ⟨hs, ht⟩).mono (prod_mono hSK hSK))
      ((hcψ (s, t) ⟨hs, ht⟩).mono (prod_mono hSK hSK)) hφS
  calc ∑ e ∈ F, ENNReal.ofReal (edgeCoeff e) * ENNReal.ofReal |edgeValue (b t) e - edgeValue (b s) e|
      = ENNReal.ofReal (∑ e ∈ F, edgeCoeff e * |edgeValue (b t) e - edgeValue (b s) e|) :=
        hconv (s, t)
    _ ≤ ENNReal.ofReal |t - s| := ENNReal.ofReal_le_ofReal hreal

/-- The estimate on a gap, from the affine form and the estimate at its endpoints. -/
theorem cocDist_le_on_gap {l r : ℝ} (hlr : l < r)
    (haff : ∀ t ∈ Icc l r, ∀ x y, b t x y = (r - t) / (r - l) * b l x y + (t - l) / (r - l) * b r x y)
    (hend : cocDist (b l) (b r) ≤ ENNReal.ofReal |r - l|) {u v : ℝ} (hu : u ∈ Icc l r) (hv : v ∈ Icc l r) :
    cocDist (b u) (b v) ≤ ENNReal.ofReal |v - u| := by
  have hpos : 0 < r - l := sub_pos.2 hlr
  have hedge : ∀ e : EdgeIndex, edgeValue (b v) e - edgeValue (b u) e =
      (v - u) / (r - l) * (edgeValue (b r) e - edgeValue (b l) e) := by
    intro e
    unfold edgeValue
    rw [haff v hv, haff u hu]
    field_simp
    ring
  have hterm : ∀ e : EdgeIndex, ENNReal.ofReal (edgeCoeff e) * ENNReal.ofReal |edgeValue (b v) e - edgeValue (b u) e| =
      ENNReal.ofReal |(v - u) / (r - l)| * (ENNReal.ofReal (edgeCoeff e) *
        ENNReal.ofReal |edgeValue (b r) e - edgeValue (b l) e|) := by
    intro e
    rw [hedge e, abs_mul, ENNReal.ofReal_mul (abs_nonneg _), mul_left_comm]
  have hcd : cocDist (b u) (b v) = ENNReal.ofReal |(v - u) / (r - l)| * cocDist (b l) (b r) := by
    unfold cocDist
    rw [← ENNReal.tsum_mul_left]
    exact tsum_congr hterm
  rw [hcd]
  calc ENNReal.ofReal |(v - u) / (r - l)| * cocDist (b l) (b r)
      ≤ ENNReal.ofReal |(v - u) / (r - l)| * ENNReal.ofReal |r - l| := by gcongr
    _ = ENNReal.ofReal (|(v - u) / (r - l)| * |r - l|) := (ENNReal.ofReal_mul (abs_nonneg _)).symm
    _ = ENNReal.ofReal |v - u| := by
      rw [← abs_mul, div_mul_cancel₀ _ hpos.ne']

/-- The weighted Lipschitz estimate on all of `[0, L]`. -/
theorem cocDist_le_on_Icc (hKc : IsClosed K) (h0 : 0 ∈ K) (hL : L ∈ K) (hSK : S ⊆ K) (hKS : K ⊆ closure S)
    (hcont : ∀ x y, ContinuousOn (fun t => b t x y) K)
    (haff : ∀ l ∈ K, ∀ r ∈ K, l < r → Ioo l r ∩ K = ∅ → ∀ t ∈ Icc l r, ∀ x y,
      b t x y = (r - t) / (r - l) * b l x y + (t - l) / (r - l) * b r x y)
    (hS : ∀ s ∈ S, ∀ t ∈ S, cocDist (b s) (b t) ≤ ENNReal.ofReal |t - s|) :
    ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L, cocDist (b s) (b t) ≤ ENNReal.ofReal |t - s| := by
  have hKb := cocDist_le_on_closure hSK hKS hcont hS
  exact ext_bound hKc h0 hL (fun s t => cocDist (b s) (b t))
    (fun x y => cocDist_comm _ _) (fun x y z => cocDist_triangle _ _ _) hKb
    (fun l hl r hr hlr hE u hu v hv =>
      cocDist_le_on_gap hlr (haff l hl r hr hlr hE) (hKb l hl r hr) hu hv)

/-- Additivity and domination pass from `S` to `[0, L]`. -/
theorem additive_dominated_on_Icc {T : Vertex → Vertex → ℝ} (hKc : IsClosed K) (h0 : 0 ∈ K) (hL : L ∈ K)
    (hSK : S ⊆ K) (hKS : K ⊆ closure S) (hcont : ∀ x y, ContinuousOn (fun t => b t x y) K)
    (haff : ∀ l ∈ K, ∀ r ∈ K, l < r → Ioo l r ∩ K = ∅ → ∀ t ∈ Icc l r, ∀ x y,
      b t x y = (r - t) / (r - l) * b l x y + (t - l) / (r - l) * b r x y)
    (hadd : ∀ t ∈ S, Additive (b t)) (hdom : ∀ t ∈ S, ∀ x y, |b t x y| ≤ T x y) :
    ∀ t ∈ Icc 0 L, Additive (b t) ∧ ∀ x y, |b t x y| ≤ T x y := by
  have hKadd : ∀ t ∈ K, Additive (b t) := by
    intro t ht x y z
    have heq : EqOn (fun t => b t x z) (fun t => b t x y + b t y z) S := fun s hs => hadd s hs x y z
    exact heq.of_subset_closure (hcont x z) ((hcont x y).add (hcont y z)) hSK hKS ht
  have hKdom : ∀ t ∈ K, ∀ x y, |b t x y| ≤ T x y := by
    intro t ht x y
    exact ContinuousWithinAt.closure_le (hKS ht)
      (continuous_abs.comp_continuousOn (hcont x y) |>.continuousWithinAt ht |>.mono hSK)
      continuousWithinAt_const (fun s hs => hdom s hs x y)
  intro t ht
  obtain ⟨l, r, hl, hr, hlt, htr, hE, -, -⟩ := exists_nearest_nodes hKc h0 hL ht
  by_cases htK : t ∈ K
  · exact ⟨hKadd t htK, hKdom t htK⟩
  have hlt' : l < t := lt_of_le_of_ne hlt (fun h => htK (h ▸ hl))
  have htr' : t < r := lt_of_le_of_ne htr (fun h => htK (h ▸ hr))
  have hlr : l < r := hlt'.trans htr'
  have hpos : 0 < r - l := sub_pos.2 hlr
  have hform := haff l hl r hr hlr hE t ⟨hlt, htr⟩
  have hmu : 0 ≤ (t - l) / (r - l) := div_nonneg (sub_nonneg.2 hlt) hpos.le
  have hlam : 0 ≤ (r - t) / (r - l) := div_nonneg (sub_nonneg.2 htr) hpos.le
  have hsum : (r - t) / (r - l) + (t - l) / (r - l) = 1 := by
    field_simp
    ring
  refine ⟨fun x y z => ?_, fun x y => ?_⟩
  · rw [hform x z, hform x y, hform y z, hKadd l hl x y z, hKadd r hr x y z]
    ring
  · rw [hform x y]
    calc |(r - t) / (r - l) * b l x y + (t - l) / (r - l) * b r x y|
        ≤ |(r - t) / (r - l) * b l x y| + |(t - l) / (r - l) * b r x y| := abs_add_le _ _
      _ = (r - t) / (r - l) * |b l x y| + (t - l) / (r - l) * |b r x y| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hlam, abs_of_nonneg hmu]
      _ ≤ (r - t) / (r - l) * T x y + (t - l) / (r - l) * T x y := by
        gcongr
        · exact hKdom l hl x y
        · exact hKdom r hr x y
      _ = T x y := by rw [← add_mul, hsum, one_mul]

end Family

end VarParamAux

end AhlbergHoffman.A2.PartF
