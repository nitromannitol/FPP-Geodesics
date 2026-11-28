/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Route.DefectLong.DEFL5.StrictCore
public import AhlbergHoffman.A2.PartD.Route.DefectLong.DEFL5.PlanarDefs

/-!
# The deterministic core of the ordering of restricted Busemann increments

If the end of `g` lies below the end of `f` along the boundary of the half-plane, then the restricted
Busemann increments satisfy `B_g^H(p_i, p_j) ≤ B_f^H(p_i, p_j)` for `i < j` (planar crossing of
near-minimizing walks `p_i → f_l` and `p_j → g_k`, and the exchange inequality).
-/

@[expose] public section

open Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.A2.PartD

variable {ω : Config}

/-- Cutting a near-minimizing walk at one of its vertices, in real numbers. -/
theorem split_real {H : Set (ℤ × ℤ)} {u w v : ℤ × ℤ} (P : grid.Walk u w)
    (hP : ∀ z ∈ P.support, z ∈ H) (hv : v ∈ P.support) {ε : ℝ≥0}
    (hle : (walkCost ω P : ℝ≥0∞) ≤ passageTimeIn ω H u w + ε) (hfin : passageTimeIn ω H u w ≠ ⊤) :
    passageTimeIn ω H u v ≠ ⊤ ∧ passageTimeIn ω H v w ≠ ⊤ ∧
      (passageTimeIn ω H u v).toReal + (passageTimeIn ω H v w).toReal ≤
        (passageTimeIn ω H u w).toReal + ε := by
  have h1 := passageTimeIn_split_le (ω := ω) P hP hv
  have hb : passageTimeIn ω H u w + ε ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hfin, ENNReal.coe_ne_top⟩
  have h2 := h1.trans hle
  have ha := ENNReal.add_ne_top.1 (ne_top_of_le_ne_top hb h2)
  refine ⟨ha.1, ha.2, ?_⟩
  have := ENNReal.toReal_mono hb h2
  rw [ENNReal.toReal_add ha.1 ha.2, ENNReal.toReal_add hfin ENNReal.coe_ne_top] at this
  simpa using this

/-- **Ordering of restricted Busemann increments** (deterministic core). -/
theorem busemann_le_of_below {n t : ℤ × ℤ} (hpl : HalfPlanePlanar n t) (hpos : ∀ e : Edge, 0 < ω e)
    {f g : ℕ → ℤ × ℤ} (hfi : Function.Injective f) (hgi : Function.Injective g)
    (hf : ∀ k, grid.Adj (f k) (f (k + 1))) (hg : ∀ k, grid.Adj (g k) (g (k + 1)))
    (hfs : Tendsto (fun k => nCoord n (f k)) atTop atTop)
    (hgs : Tendsto (fun k => nCoord n (g k)) atTop atTop)
    (hdisj : ∃ N : ℕ, ∀ i j, N ≤ i → N ≤ j → f i ≠ g j) (hbel : EndBelow n g f)
    {i j : ℤ} (hij : i < j) {bg bf : ℝ}
    (hff : ∀ᶠ k in atTop, passageTimeIn ω (fwdHalfPlane n t) (bdrySite n t i) (f k) ≠ ⊤ ∧
      passageTimeIn ω (fwdHalfPlane n t) (bdrySite n t j) (f k) ≠ ⊤)
    (hgf : ∀ᶠ k in atTop, passageTimeIn ω (fwdHalfPlane n t) (bdrySite n t i) (g k) ≠ ⊤ ∧
      passageTimeIn ω (fwdHalfPlane n t) (bdrySite n t j) (g k) ≠ ⊤)
    (hBg : Tendsto (fun k => (passageTimeIn ω (fwdHalfPlane n t) (bdrySite n t i) (g k)).toReal -
      (passageTimeIn ω (fwdHalfPlane n t) (bdrySite n t j) (g k)).toReal) atTop (𝓝 bg))
    (hBf : Tendsto (fun k => (passageTimeIn ω (fwdHalfPlane n t) (bdrySite n t i) (f k)).toReal -
      (passageTimeIn ω (fwdHalfPlane n t) (bdrySite n t j) (f k)).toReal) atTop (𝓝 bf)) :
    bg ≤ bf := by
  set H := fwdHalfPlane n t with hH
  set pi := bdrySite n t i with hpi
  set pj := bdrySite n t j with hpj
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hε4 : 0 < ε / 4 := by positivity
  obtain ⟨N, hN⟩ := hdisj
  have evNf : ∀ᶠ k in atTop, n.1 * t.1 + n.2 * t.2 < nCoord n (f k) :=
    hfs.eventually (eventually_gt_atTop (n.1 * t.1 + n.2 * t.2))
  have evNg : ∀ᶠ k in atTop, n.1 * t.1 + n.2 * t.2 < nCoord n (g k) :=
    hgs.eventually (eventually_gt_atTop (n.1 * t.1 + n.2 * t.2))
  have evHf : ∀ᶠ k in atTop, f k ∈ H :=
    hfs.eventually (eventually_ge_atTop (n.1 * t.1 + n.2 * t.2))
  have evHg : ∀ᶠ k in atTop, g k ∈ H :=
    hgs.eventually (eventually_ge_atTop (n.1 * t.1 + n.2 * t.2))
  have evg := hBg.eventually (lt_mem_nhds (show bg - ε / 4 < bg by linarith))
  have evf := hBf.eventually (gt_mem_nhds (show bf < bf + ε / 4 by linarith))
  obtain ⟨K, hK⟩ := eventually_atTop.1
    (hgf.and (evHg.and (evg.and ((eventually_ge_atTop N).and evNg))))
  obtain ⟨L, hL⟩ := eventually_atTop.1
    (hff.and (evHf.and (evf.and ((eventually_ge_atTop N).and evNf))))
  have hK0 := hK K le_rfl
  have hL0 := hL L le_rfl
  set ε' : ℝ≥0 := (ε / 4).toNNReal with hε'
  have hε'pos : 0 < ε' := by simpa [hε'] using hε4
  have hε'val : (ε' : ℝ) = ε / 4 := Real.coe_toNNReal _ hε4.le
  obtain ⟨P, hPp, hP, hPc⟩ := exists_path_le_add hpos hL0.1.1 hε'pos
  obtain ⟨Q, hQp, hQ, hQc⟩ := exists_path_le_add hpos hK0.1.2 hε'pos
  obtain ⟨v, hvP, hvQ⟩ := hpl.cross i j hij f g L K P Q hPp hQp hfi hgi (fun _ => hL0.2.2.2.2) (fun _ => hK0.2.2.2.2)
    hf hg hfs hgs hP hQ
    (fun m hm => (hL m hm).2.1) (fun m hm => (hK m hm).2.1) hbel
  have key : ∃ k' ≥ K, ∃ l' ≥ L,
      (passageTimeIn ω H pi (g k')).toReal - (passageTimeIn ω H pj (g k')).toReal ≤
        (passageTimeIn ω H pi (f l')).toReal - (passageTimeIn ω H pj (f l')).toReal + 2 * ε' := by
    rcases hvP with hvP | ⟨m, hm, rfl⟩
    · rcases hvQ with hvQ | ⟨m, hm, rfl⟩
      · -- both walks
        obtain ⟨a1, a2, a3⟩ := split_real P hP hvP hPc hL0.1.1
        obtain ⟨b1, b2, b3⟩ := split_real Q hQ hvQ hQc hK0.1.2
        have t1 := toReal_passageTimeIn_triangle (ω := ω) (H := H) a1 b2
        have t2 := toReal_passageTimeIn_triangle (ω := ω) (H := H) b1 a2
        exact ⟨K, le_rfl, L, le_rfl, by linarith⟩
      · -- `v` on the tail of `g`
        obtain ⟨a1, a2, a3⟩ := split_real P hP hvP hPc hL0.1.1
        have hm' := hK m hm
        have t2 := toReal_passageTimeIn_triangle (ω := ω) (H := H) hm'.1.2 a2
        refine ⟨m, hm, L, le_rfl, ?_⟩
        have : (0 : ℝ) ≤ ε' := ε'.coe_nonneg
        linarith
    · rcases hvQ with hvQ | ⟨m', hm', hgm⟩
      · -- `v` on the tail of `f`
        obtain ⟨b1, b2, b3⟩ := split_real Q hQ hvQ hQc hK0.1.2
        have hm2 := hL m hm
        have t1 := toReal_passageTimeIn_triangle (ω := ω) (H := H) hm2.1.1 b2
        refine ⟨K, le_rfl, m, hm, ?_⟩
        have : (0 : ℝ) ≤ ε' := ε'.coe_nonneg
        linarith
      · exact absurd hgm.symm (hN m m' (hL m hm).2.2.2.1 (hK m' hm').2.2.2.1)
  obtain ⟨k', hk', l', hl', hkl⟩ := key
  have h1 := (hK k' hk').2.2.1
  have h2 := (hL l' hl').2.2.1
  rw [hε'val] at hkl
  linarith

end AhlbergHoffman.A2.PartD
