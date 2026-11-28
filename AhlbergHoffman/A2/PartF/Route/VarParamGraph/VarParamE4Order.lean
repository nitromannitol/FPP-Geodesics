/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.VarParamGraph
public import AhlbergHoffman.A2.PartF.Stmt.VarParam
public import AhlbergHoffman.A2.PartF.Stmt.VarParamCovariance
public import AhlbergHoffman.A2.PartF.Stmt.PalmSystem

/-!
# Order and shift transport for node extrema and tight trajectories

The jump-set transport uses covariance directly and
therefore permits every real anchoring constant.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace VarParamGraphAux

/-- Translate the anchored coalescent family using pointwise covariance of the one-sided data. -/
theorem jumpSetIntPlus_shift_of_covariance {P : Measure Config} {μ : PlaneNorm} {J : Chart} {O : OneSided}
    {Ms : ℝ} {S : Set (Config × Slope)} {ω : Config} {z : Vertex}
    (hGp : ∀ ρ ∈ slopeSet P ∩ J.int μ, ∀ x,
      O.Gp ρ (latticeShift z ω) x = fun n => O.Gp ρ ω (x + z) n - z)
    (hGm : ∀ ρ ∈ slopeSet P ∩ J.int μ, ∀ x,
      O.Gm ρ (latticeShift z ω) x = fun n => O.Gm ρ ω (x + z) n - z)
    (hBp : ∀ ρ ∈ slopeSet P ∩ J.int μ, ∀ x y,
      O.Bp ρ (latticeShift z ω) x y = O.Bp ρ ω (x + z) (y + z))
    (hBm : ∀ ρ ∈ slopeSet P ∩ J.int μ, ∀ x y,
      O.Bm ρ (latticeShift z ω) x y = O.Bm ρ ω (x + z) (y + z))
    {ρ : Slope} (h : ρ ∈ jumpSetIntPlus P μ J O Ms S ω) :
    ρ ∈ jumpSetIntPlus P μ J O Ms S (latticeShift z ω) := by
  have hρ : ρ ∈ slopeSet P ∩ J.int μ := ⟨h.1.1, h.1.2.1⟩
  have hne (w : Vertex) (hw : O.Gp ρ ω w ≠ O.Gm ρ ω w) :
      O.Gp ρ (latticeShift z ω) (w - z) ≠ O.Gm ρ (latticeShift z ω) (w - z) := by
    rw [hGp ρ hρ, hGm ρ hρ, sub_add_cancel]
    intro he
    apply hw
    funext n
    have ht := congrArg (fun v : Vertex => v + z) (congrFun he n)
    simpa only [sub_add_cancel] using ht
  have hanchor : ∀ x, IsAnchoredTwoSided P μ J O Ms (latticeShift z ω) x ρ := by
    intro x
    obtain ⟨_, _, w, hw, hgap⟩ := (h.2.2.1 (x + z)).left
    obtain ⟨_, _, v, hv, hgap'⟩ := (h.2.2.1 (x + z)).right
    constructor
    · refine ⟨hρ.1, hρ.2, w - z, hne w hw, ?_⟩
      simpa only [hBp ρ hρ, hBm ρ hρ, sub_add_cancel] using hgap
    · refine ⟨hρ.1, hρ.2, v - z, hne v hv, ?_⟩
      simpa only [hBp ρ hρ, hBm ρ hρ, sub_add_cancel] using hgap'
  have hjump : ρ ∈ jumpSet P μ J O (latticeShift z ω) := by
    refine ⟨hρ.1, hρ.2, ?_⟩
    intro he
    apply h.1.2.2
    funext x y
    have hh := congrFun (congrFun he (x - z)) (y - z)
    simpa only [hBp ρ hρ, hBm ρ hρ, sub_add_cancel] using hh
  refine ⟨hjump, ?_, hanchor, ?_, ?_⟩
  · obtain ⟨v, hv⟩ := h.2.1
    refine ⟨v - z, ?_⟩
    rw [latticeShift_latticeShift, add_comm z (v - z), sub_add_cancel]
    exact hv
  · intro x y
    obtain ⟨i, j, ht⟩ := h.2.2.2.1 (x + z) (y + z)
    rw [hGp ρ hρ, hGp ρ hρ]
    exact ⟨i, j, fun k => congrArg (fun v : Vertex => v - z) (ht k)⟩
  · intro x y
    obtain ⟨i, j, ht⟩ := h.2.2.2.2 (x + z) (y + z)
    rw [hGm ρ hρ, hGm ρ hρ]
    exact ⟨i, j, fun k => congrArg (fun v : Vertex => v - z) (ht k)⟩

theorem marked_nodes_interval {C : Canon} {J : Chart} {O : OneSided} {ω : Config}
    {ρ : Slope} {L : ℝ} (hL : 0 ≤ L)
    (hlen : ENNReal.ofReal L = varLength C J O ω ρ)
    (hK : varNodes C J O ω ρ ⊆ Icc 0 (varLength C J O ω ρ).toReal ∧
      0 ∈ varNodes C J O ω ρ ∧ (varLength C J O ω ρ).toReal ∈ varNodes C J O ω ρ) :
    varNodes C J O ω ρ ⊆ Icc 0 L ∧ 0 ∈ varNodes C J O ω ρ ∧ L ∈ varNodes C J O ω ρ := by
  simpa only [← hlen, ENNReal.toReal_ofReal hL] using hK

theorem interval_order_transport {f : ℝ → ℝ} {L M : ℝ} (hL : 0 ≤ L)
    (hf : BijOn f (Icc 0 L) (Icc 0 M)) (hm : StrictMonoOn f (Icc 0 L)) :
    f 0 = 0 ∧ f L = M := by
  have hz : 0 ∈ Icc 0 L := ⟨le_rfl, hL⟩
  have hl : L ∈ Icc 0 L := ⟨hL, le_rfl⟩
  have hM : 0 ≤ M := (hf.mapsTo hz).1.trans (hf.mapsTo hz).2
  obtain ⟨a, ha, hea⟩ := hf.surjOn ⟨le_rfl, hM⟩
  obtain ⟨b, hb, heb⟩ := hf.surjOn ⟨hM, le_rfl⟩
  exact ⟨le_antisymm ((hm.monotoneOn hz ha ha.1).trans_eq hea) (hf.mapsTo hz).1,
    le_antisymm (hf.mapsTo hl).2 (heb ▸ hm.monotoneOn hb hl hb.2)⟩

theorem strictMonoOn_of_lower_bound {f : ℝ → ℝ} {L c : ℝ} (hc : 0 < c)
    (h : ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L, s ≤ t → c * (t-s) ≤ f t - f s) :
    StrictMonoOn f (Icc 0 L) := by
  intro s hs t ht hst
  have hp := mul_pos hc (sub_pos.mpr hst)
  have hb := h s hs t ht hst.le
  linarith only [hp, hb]

/-- An increasing interval bijection carries the last node before a time and
first node after it to the corresponding nodes in the image. -/
theorem node_extrema_transport {K H : Set ℝ} {L M : ℝ} {f : ℝ → ℝ}
    (hK : IsClosed K) (hH : IsClosed H) (hsub : K ⊆ Icc 0 L)
    (hz : 0 ∈ K) (hl : L ∈ K) (hf : BijOn f (Icc 0 L) (Icc 0 M))
    (hm : StrictMonoOn f (Icc 0 L)) (himage : f '' K = H)
    {t : ℝ} (ht : t ∈ Icc 0 L) :
    sSup (H ∩ Icc 0 (f t)) = f (sSup (K ∩ Icc 0 t)) ∧
    sInf (H ∩ Icc (f t) M) = f (sInf (K ∩ Icc t L)) := by
  have hlow : f '' (K ∩ Icc 0 t) = H ∩ Icc 0 (f t) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨himage ▸ mem_image_of_mem f hx.1, (hf.mapsTo (hsub hx.1)).1,
        hm.monotoneOn (hsub hx.1) ht hx.2.2⟩
    · rintro ⟨hy, _, hyt⟩
      obtain ⟨x, hx, rfl⟩ := himage.symm ▸ hy
      exact ⟨x, ⟨hx, (hsub hx).1, (hm.le_iff_le (hsub hx) ht).1 hyt⟩, rfl⟩
  have hupp : f '' (K ∩ Icc t L) = H ∩ Icc (f t) M := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨himage ▸ mem_image_of_mem f hx.1,
        hm.monotoneOn ht (hsub hx.1) hx.2.1, (hf.mapsTo (hsub hx.1)).2⟩
    · rintro ⟨hy, hyt, _⟩
      obtain ⟨x, hx, rfl⟩ := himage.symm ▸ hy
      exact ⟨x, ⟨hx, (hm.le_iff_le ht (hsub hx)).1 hyt, (hsub hx).2⟩, rfl⟩
  have hc := (isCompact_Icc (a := 0) (b := t)).inter_left hK
  have hd := (isCompact_Icc (a := t) (b := L)).inter_left hK
  have hn : (K ∩ Icc 0 t).Nonempty := ⟨0, hz, le_rfl, ht.1⟩
  have hn' : (K ∩ Icc t L).Nonempty := ⟨L, hl, ht.2, le_rfl⟩
  have hs := hc.sSup_mem hn
  have hi := hd.sInf_mem hn'
  constructor
  · apply le_antisymm
    · apply csSup_le
      · rw [← hlow]; exact hn.image f
      · intro y hy
        obtain ⟨x, hx, rfl⟩ := hlow.symm ▸ hy
        exact hm.monotoneOn (hsub hx.1) (hsub hs.1) (le_csSup hc.bddAbove hx)
    · exact le_csSup ((isCompact_Icc.inter_left hH).bddAbove)
        (hlow ▸ mem_image_of_mem f hs)
  · apply le_antisymm
    · exact csInf_le ((isCompact_Icc.inter_left hH).bddBelow)
        (hupp ▸ mem_image_of_mem f hi)
    · apply le_csInf
      · rw [← hupp]; exact hn'.image f
      · intro y hy
        obtain ⟨x, hx, rfl⟩ := hupp.symm ▸ hy
        exact hm.monotoneOn (hsub hi.1) (hsub hx.1) (csInf_le hd.bddBelow hx)

end VarParamGraphAux
end AhlbergHoffman.A2.PartF
