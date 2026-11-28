/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Part2.SelectorAux8

/-!
# Selector helpers 9: the characterization, soundness (topic `Selector`, P2-13, step S2)

A confined bigeodesic whose upper arm is weakly between `a` and `b` has upper label in `J.arc \ D_J`:
a label outside the arc would put the arm outside the circular interval (extended order lemma, `SelFacts.orderExt`).
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace AhlbergHoffman.Bigeo.Part2

variable {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)}
variable {J : Chart μ D₀} {DJ : ChartPartition J} {ω : Config} {a b : ℕ → ℤ × ℤ}

theorem SelFacts.backward (hF : SelFacts J DJ ω a b) {p : ℤ → ℤ × ℤ} (hinj : Function.Injective p)
    (hbig : IsBigeodesic ω p) (hp0 : p 0 = 0) {H₀ : ℕ}
    (hcone : ∀ n : ℕ, toPlane (p n) ∈ upperCone J 0 H₀) (h : WBtw J a (upperArm p) b) :
    ∃ ρ ∈ J.arc \ DJ.all, BusemannLinearTo ω (upperArm p) ρ := by
  have hg := upperArm_mem_rays_of_zero hbig hp0
  set g := upperArm p with hgdef
  obtain ⟨ρ, hsupp, hl, hdir⟩ := hF.label g hg
  have hρD : ρ ∉ D₀ ∪ DJ.all := fun hm => hF.nobig p hinj hbig ρ hm hl
  have hρD₀ : ρ ∉ D₀ := fun hm => hρD (Or.inl hm)
  have hρDJ : ρ ∉ DJ.all := fun hm => hρD (Or.inr hm)
  rcases h with hga | hgb | hbtw
  · exfalso
    have : J.ρl = ρ := ForkCount.label_unique (hga ▸ hF.la : BusemannLinearTo ω g J.ρl) hl
    exact hρD₀ (this ▸ J.ρl_mem)
  · exfalso
    have : J.ρr = ρ := ForkCount.label_unique (hgb ▸ hF.lb : BusemannLinearTo ω g J.ρr) hl
    exact hρD₀ (this ▸ J.ρr_mem)
  have hcof : Tendsto g atTop cofinite := by
    rw [← Nat.cofinite_eq_atTop]; exact (hF.planar hg).injective.tendsto_cofinite
  obtain ⟨u, hu⟩ := R418.Sector.dir_nonempty hcof
  have hu' : u ∈ dirFrom g := by
    have : dirFrom g = dir g := by
      have h0 : g 0 = 0 := by simp [hgdef, hp0]
      simp [dirFrom, h0]
    rw [this]; exact hu
  have hucontact : u ∈ contactArc μ ρ := hdir hu'
  have hupos : 0 < inner ℝ J.F.e₂ u := dir_pos J hcof hcone hu
  have hsub : (contactArc μ ρ).Subsingleton := by
    by_contra hns
    exact hρD₀ (hF.base.2.2.2.1 ρ hsupp (Set.not_subsingleton_iff.1 hns))
  have hall : ∀ d ∈ contactArc μ ρ, 0 < inner ℝ J.F.e₂ d := fun d hd => by
    rw [hsub hd hucontact]; exact hupos
  have hρup : ρ ∈ upperDual μ J.F := ⟨hsupp, u, hucontact, hupos⟩
  have n_ag : a ≠ g := SelFacts.ne_of_label hF.la hl (fun h => hρD₀ (h ▸ J.ρl_mem))
  have n_gb : g ≠ b := SelFacts.ne_of_label hl hF.lb (fun h => hρD₀ (h ▸ J.ρr_mem))
  have hh := hF.heights
  have hgh : Tendsto (fun n => J.x2 (g n)) atTop atTop :=
    tendsto_x2_of_cone J (hF.planar hg).injective hcone
  have hg0 : g 0 = a 0 := by simp [hgdef, hp0, (hF.ha).1]
  have hb0 : b 0 = a 0 := by simp [(hF.hb).1, (hF.ha).1]
  refine ⟨ρ, ⟨⟨hρup, ?_, ?_⟩, hρDJ⟩, hl⟩
  · by_contra hlt
    push Not at hlt
    -- `ρ` left of `ρ_ℓ`: `g` is left of `a`, `a` left of `b`, so `g, a, b` is a chart betweenness
    have o := (hF.orderExt a hF.ha g hg J.ρl J.ρl_mem_arc ρ hsupp hall hF.la hl).2 hlt
    have hbt := chartBtw_of_arrivesLeft J (hF.planar hg) (hF.planar hF.ha) (hF.planar hF.hb)
      (by simp [(hF.ha).1, hg0]) (by simp [(hF.hb).1, hg0, (hF.ha).1])
      (hF.treeLike hg hF.ha) (hF.treeLike hF.ha hF.hb) (hF.treeLike hg hF.hb) n_ag.symm hF.ne_ab
      (SelFacts.ne_of_label hl hF.lb (fun h => hρD₀ (h ▸ J.ρr_mem))) hgh hh.1 hh.2 o.2 hF.order_ab
    exact hbtw.not_rotate hbt
  · by_contra hlt
    push Not at hlt
    have o := (hF.orderExt b hF.hb g hg J.ρr J.ρr_mem_arc ρ hsupp hall hF.lb hl).1 hlt
    have hbt := chartBtw_of_arrivesLeft J (hF.planar hF.ha) (hF.planar hF.hb) (hF.planar hg)
      (by simp [(hF.hb).1, (hF.ha).1]) (by simp [hg0]) (hF.treeLike hF.ha hF.hb)
      (hF.treeLike hF.hb hg) (hF.treeLike hF.ha hg) hF.ne_ab
      (SelFacts.ne_of_label hF.lb hl (fun h => hρD₀ (h ▸ J.ρr_mem))) n_ag hh.1 hh.2 hgh hF.order_ab o.2
    exact hbtw.not_swap hbt

end AhlbergHoffman.Bigeo.Part2
