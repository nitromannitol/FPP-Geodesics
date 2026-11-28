/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.Multiplicity
public import AhlbergHoffman.A2.PartF.Stmt.ConeConfinement
public import AhlbergHoffman.A2.PartF.Route.Multiplicity.CouplingLowering
public import AhlbergHoffman.A2.PartF.Route.ConeConfinement.Basic
public import AhlbergHoffman.A2.PartE.Infra.Excess.FixedSlope
public import AhlbergHoffman.Bigeo.Part2.BinBoundAux3
public import AhlbergHoffman.Infra.Shape.Bypass

/-!
# The lowered configuration has cone height at most `H₀ + 2`

Let `ω ≤ ω'` agree off the edge `e₀ ∋ 0`. For a slope `s` at which both configurations are fixed-slope good (the
canonical ray `G_s(x)` is a ray linear to `s` and the only such ray, at every root `x`), the canonical ray
`G_s(0; ω)` either avoids `e₀`, and then it is a ray of `ω'` linear to `s`, hence equal to `G_s(0; ω')`; or it
traverses `e₀ = {0, v}` at its first step (rays are simple), and its tail from `v` avoids `e₀` and equals `G_s(v; ω')`.
In both cases it lies in the cone of height `H₀` at a vertex of `K₁(0)` (cone confinement of `ω'`), hence in
the cone of height `H₀ + 2` at `0`. The nonemptiness of `Sbi(0; ω) ∩ I` is proved in `CouplingLowering.lean`.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped NNReal

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux

namespace MultiplicityAux

/-- A ray of `ω` avoiding `e₀` remains a ray of `ω' ≥ ω` (agreeing with `ω` off `e₀`), and stays linear to `s`. -/
theorem isRay_busemannLinearTo_of_avoids {ω ω' : Config} {e₀ : Edge}
    (hoff : ∀ f : Edge, f ≠ e₀ → ω f = ω' f) (hle : ω e₀ ≤ ω' e₀) {h : ℕ → Vertex} {s : Slope}
    (hh : IsRay ω h) (hav : ∀ n : ℕ, s(h n, h (n + 1)) ≠ (e₀ : Sym2 Vertex))
    (hlin : BusemannLinearTo ω h s) : IsRay ω' h ∧ BusemannLinearTo ω' h s := by
  have hmono : ∀ e, ω e ≤ ω' e := fun e => by
    by_cases he : e = e₀
    · subst he
      exact hle
    · exact (hoff e he).le
  have hray : IsRay ω' h :=
    (Bigeo.Part1.isGeodesic_of_le_of_eq_on ω ω' hmono).2.1 h hh fun n e hne =>
      (hoff e fun hee => hav n (by rw [← hne, hee])).symm
  exact ⟨hray, (busemannLinearTo_iff_of_isRay hoff hh hray s).1 hlin⟩

/-- A neighbour of `0` lies in `K₁(0)`. -/
theorem mem_boxK_one_of_adj {v : Vertex} (h : grid.Adj 0 v) : v ∈ boxK 1 0 := by
  rw [Shape.grid_adj_iff] at h
  obtain ⟨a, b⟩ := v
  simp only [Shape.IsStep, Prod.fst_zero, Prod.snd_zero, sub_zero] at h
  have hab : -1 ≤ a ∧ a ≤ 1 ∧ -1 ≤ b ∧ b ≤ 1 := by omega
  rw [mem_boxK, mem_cubeK]
  simp only [sub_zero]
  obtain ⟨h1, h2, h3, h4⟩ := hab
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3, by exact_mod_cast h4⟩

/-- The upward cone at a vertex of `K₁(0)` lies in the upward cone at `0` of height two larger. -/
theorem Qplus_subset_of_mem_boxK {v : Vertex} (hv : v ∈ boxK 1 0) (H : ℝ) :
    Qplus v H ⊆ Qplus 0 (H + 2) := by
  intro w hw
  rw [mem_boxK, mem_cubeK] at hv
  simp only [sub_zero] at hv
  rw [mem_Qplus] at hw ⊢
  simp only [Prod.fst_zero, Prod.snd_zero, Int.cast_zero, sub_zero]
  have h1 : |(w.1 : ℝ)| ≤ |(w.1 : ℝ) - v.1| + |(v.1 : ℝ)| := by
    simpa using abs_sub_le (w.1 : ℝ) v.1 0
  have h2 : |(v.1 : ℝ)| ≤ 1 := abs_le.2 ⟨hv.1, hv.2.1⟩
  have h3 : sJ = 1 / 3 := rfl
  rw [h3] at hw ⊢
  linarith [hv.2.2.1, hv.2.2.2]

/-- The downward cone at a vertex of `K₁(0)` lies in the downward cone at `0` of height two larger. -/
theorem Qminus_subset_of_mem_boxK {v : Vertex} (hv : v ∈ boxK 1 0) (H : ℝ) :
    Qminus v H ⊆ Qminus 0 (H + 2) := by
  intro w hw
  rw [mem_boxK, mem_cubeK] at hv
  simp only [sub_zero] at hv
  rw [mem_Qminus] at hw ⊢
  simp only [Prod.fst_zero, Prod.snd_zero, Int.cast_zero, sub_zero]
  have h1 : |(w.1 : ℝ)| ≤ |(w.1 : ℝ) - v.1| + |(v.1 : ℝ)| := by
    simpa using abs_sub_le (w.1 : ℝ) v.1 0
  have h2 : |(v.1 : ℝ)| ≤ 1 := abs_le.2 ⟨hv.1, hv.2.1⟩
  have h3 : sJ = 1 / 3 := rfl
  rw [h3] at hw ⊢
  linarith [hv.2.2.1, hv.2.2.2]

/-- **The canonical ray of the lowered configuration.** If `ω ≤ ω'` agree off `e₀ ∋ 0` and both are fixed-slope good
for `s`, then `G_s(0; ω)` is `G_s(0; ω')`, or its tail after the first step is `G_s(v; ω')` for a neighbour `v` of
`0`. -/
theorem canonicalRay_lowered_cases {G : Config → Vertex → Ray} {s : Slope} {ω ω' : Config} {e₀ : Edge}
    (hoff : ∀ f : Edge, f ≠ e₀ → ω f = ω' f) (hle : ω e₀ ≤ ω' e₀)
    (h0 : (0 : Vertex) ∈ (e₀ : Sym2 Vertex))
    (hω : PartE.IsFixedSlopeGood G s ω) (hω' : PartE.IsFixedSlopeGood G s ω') :
    G ω 0 = G ω' 0 ∨ ∃ v : Vertex, v ∈ boxK 1 0 ∧ (fun k => G ω 0 (k + 1)) = G ω' v := by
  have hg : G ω 0 ∈ rays ω 0 := hω.2.1 0
  have hlin : BusemannLinearTo ω (G ω 0) s := (hω.2.2 0).1
  have hinj : Function.Injective (G ω 0) := (Glue.isRay_planar hω.1.1 hg.2).injective
  obtain ⟨hadj, -⟩ := hg.2
  by_cases huse : ∃ n : ℕ, s(G ω 0 n, G ω 0 (n + 1)) = (e₀ : Sym2 Vertex)
  · right
    obtain ⟨n, hn⟩ := huse
    have hn0 : n = 0 := by
      have hmem : (0 : Vertex) ∈ s(G ω 0 n, G ω 0 (n + 1)) := by rw [hn]; exact h0
      rcases Sym2.mem_iff.1 hmem with h | h
      · exact hinj (h.symm.trans hg.1.symm)
      · exact absurd (hinj (h.symm.trans hg.1.symm)) (by omega)
    subst hn0
    have hv0 : G ω 0 0 = 0 := hg.1
    have hv : grid.Adj 0 (G ω 0 1) := by simpa [hv0] using hadj 0
    refine ⟨G ω 0 1, mem_boxK_one_of_adj hv, ?_⟩
    have hray := Bigeo.Part2.isRay_tail hg.2 1
    have hlin' := (Bigeo.Part2.busemannLinearTo_tail_iff (g := G ω 0) 1).2 hlin
    have hav : ∀ m : ℕ, s(G ω 0 (m + 1), G ω 0 (m + 1 + 1)) ≠ (e₀ : Sym2 Vertex) := by
      intro m hm
      rw [← hn] at hm
      rcases Sym2.eq_iff.1 hm with ⟨h1, -⟩ | ⟨-, h2⟩
      · exact absurd (hinj h1) (by omega)
      · exact absurd (hinj h2) (by omega)
    obtain ⟨hray', hlin''⟩ := isRay_busemannLinearTo_of_avoids hoff hle hray hav hlin'
    exact (hω'.2.2 (G ω 0 1)).2 _ ⟨rfl, hray'⟩ hlin''
  · left
    push Not at huse
    obtain ⟨hray', hlin''⟩ := isRay_busemannLinearTo_of_avoids hoff hle hg.2 huse hlin
    exact (hω'.2.2 0).2 _ ⟨hg.1, hray'⟩ hlin''

/-- Membership of the canonical ray of `ω` in a cone at `0` of height `H₀ + 2`, from the cone confinement of
`ω'` at the vertices of `K₁(0)`. -/
theorem ray_mem_cone_of_cases {g g' : Vertex → Ray} {cone : Vertex → ℝ → Set Vertex} {H₀ : ℝ}
    (hnb : ∀ v ∈ boxK 1 0, cone v H₀ ⊆ cone 0 (H₀ + 2)) (h0 : (0 : Vertex) ∈ cone 0 (H₀ + 2))
    (hg0 : g 0 0 = 0) (hconf : ∀ v ∈ boxK 1 0, ∀ k, g' v k ∈ cone v H₀)
    (hcases : g 0 = g' 0 ∨ ∃ v : Vertex, v ∈ boxK 1 0 ∧ (fun k => g 0 (k + 1)) = g' v) (k : ℕ) :
    g 0 k ∈ cone 0 (H₀ + 2) := by
  have hz : (0 : Vertex) ∈ boxK 1 0 := by simp [mem_boxK, mem_cubeK]
  rcases hcases with h | ⟨v, hv, h⟩
  · rw [h]
    exact hnb 0 hz (hconf 0 hz k)
  · cases k with
    | zero => rw [hg0]; exact h0
    | succ k =>
      rw [show g 0 (k + 1) = g' v k from congrFun h k]
      exact hnb v hv (hconf v hv k)

/-- An almost sure event of the law `P` holds at the first coordinate of a coupling. -/
theorem ae_fst_of_map_eq {P : Measure Config} {ν : Measure (Config × Config)} (hν : ν.map Prod.fst = P)
    {φ : Config → Prop} (h : ∀ᵐ ω ∂P, φ ω) : ∀ᵐ p ∂ν, φ p.1 := by
  rw [← hν] at h
  exact ae_of_ae_map measurable_fst.aemeasurable h

/-- An almost sure event of the law `P` holds at the second coordinate of a coupling. -/
theorem ae_snd_of_map_eq {P : Measure Config} {ν : Measure (Config × Config)} (hν : ν.map Prod.snd = P)
    {φ : Config → Prop} (h : ∀ᵐ ω ∂P, φ ω) : ∀ᵐ p ∂ν, φ p.2 := by
  rw [← hν] at h
  exact ae_of_ae_map measurable_snd.aemeasurable h

end MultiplicityAux

open MultiplicityAux

/-- **Cone height after lowering**: the lowered configuration has cone height at
most `H₀ + 2` and still has a bigeodesic slope in the bin. -/
theorem Route.F334 (hF332 : Stmt.F332) (hF238 : Stmt.F238) (hF239 : Stmt.F239) : Stmt.F334 := by
  intro P _ hP μ hμ Q hQ C hC J hJ t₀ δ₀ γ hc α β hαβ H₀ hH₀ e₀ h0 ν hν₁ hν₂ hag
  have hgoodQ : ∀ᵐ ω ∂P, ∀ s ∈ Q, PartE.IsFixedSlopeGood (C.G s) s ω := by
    rw [ae_ball_iff hQ.2.1]
    intro s hs
    filter_upwards [ae_isMetricConfig P hP, (hC s (hQ.1 hs)).1.1.2.1,
      PartA.ae_fixed_slope_unique P hP (hC s (hQ.1 hs)).1] with ω hm hr hf
    exact ⟨hm, hr, hf⟩
  have hfst0 : ∀ᵐ ω ∂P, (∀ s ∈ Q, PartE.IsFixedSlopeGood (C.G s) s ω) ∧
      (∀ z : Vertex, ∀ H : ℝ, coneHeight C J ω z ≤ (H : EReal) → ∀ g ∈ rays ω z,
        ∀ ρ ∈ slopeSet P ∩ J.arc μ, BusemannLinearTo ω g ρ → ∀ k, g k ∈ Qplus z H) ∧
      (∀ z : Vertex, ∀ H : ℝ, coneHeight C J ω z ≤ (H : EReal) → ∀ g ∈ rays ω z,
        ∀ ρ ∈ slopeSet P, -ρ ∈ J.arc μ → BusemannLinearTo ω g ρ → ∀ k, g k ∈ Qminus z H) := by
    filter_upwards [hgoodQ, hF238 P hP hμ hQ hC hJ, hF239 P hP hμ hQ hC hJ] with ω h1 h2 h3
    exact ⟨h1, h2, h3⟩
  have hfst := ae_fst_of_map_eq hν₁ hfst0
  have hsnd : ∀ᵐ p ∂ν, ∀ s ∈ Q, PartE.IsFixedSlopeGood (C.G s) s p.2 := ae_snd_of_map_eq hν₂ hgoodQ
  filter_upwards [hag, hfst, hsnd] with p hagp hp1 hp2
  intro hA hlow
  obtain ⟨⟨ht, hcone⟩, q, hq, huse⟩ := hA
  have hδ : 0 < δ₀ := hc.2.1
  have hoff : ∀ f : Edge, f ≠ e₀ → p.2 f = p.1 f := fun f hf => (hagp f hf).symm
  have hle : p.2 e₀ ≤ p.1 e₀ := by
    rw [← NNReal.coe_le_coe]
    linarith
  refine ⟨?_, ?_⟩
  · have hρl : J.ρl ∈ Q := hJ.1
    have hρr : J.ρr ∈ Q := hJ.2.1
    have hnρl : -J.ρl ∈ Q := ConeConfinementAux.neg_mem_slopeNet hQ hρl
    have hnρr : -J.ρr ∈ Q := ConeConfinementAux.neg_mem_slopeNet hQ hρr
    have harcl : J.ρl ∈ J.arc μ := ⟨hJ.2.2.2.1, Or.inl rfl⟩
    have harcr : J.ρr ∈ J.arc μ := ⟨hJ.2.2.2.2.1, Or.inr (Or.inl rfl)⟩
    have hplus : ∀ s ∈ Q, s ∈ J.arc μ → ∀ k, C.G s p.2 0 k ∈ Qplus 0 (H₀ + 2) := by
      intro s hs hsarc k
      refine ray_mem_cone_of_cases (g := C.G s p.2) (g' := C.G s p.1) (cone := Qplus)
        (fun v hv => Qplus_subset_of_mem_boxK hv H₀) ?_ ((hp2 s hs).2.1 0).1 ?_
        (canonicalRay_lowered_cases hoff hle h0 (hp2 s hs) (hp1.1 s hs)) k
      · rw [mem_Qplus]
        have : sJ * |((0 : Vertex).1 : ℝ) - (0 : Vertex).1| = 0 := by simp
        linarith
      · intro v hv k
        exact hp1.2.1 v H₀ (hcone v hv) _ ((hp1.1 s hs).2.1 v) s ⟨hQ.1 hs, hsarc⟩
          ((hp1.1 s hs).2.2 v).1 k
    have hminus : ∀ s ∈ Q, -s ∈ J.arc μ → ∀ k, C.G s p.2 0 k ∈ Qminus 0 (H₀ + 2) := by
      intro s hs hsarc k
      refine ray_mem_cone_of_cases (g := C.G s p.2) (g' := C.G s p.1) (cone := Qminus)
        (fun v hv => Qminus_subset_of_mem_boxK hv H₀) ?_ ((hp2 s hs).2.1 0).1 ?_
        (canonicalRay_lowered_cases hoff hle h0 (hp2 s hs) (hp1.1 s hs)) k
      · rw [mem_Qminus]
        have : sJ * |((0 : Vertex).1 : ℝ) - (0 : Vertex).1| = 0 := by simp
        linarith
      · intro v hv k
        exact hp1.2.2 v H₀ (hcone v hv) _ ((hp1.1 s hs).2.1 v) s (hQ.1 hs) hsarc
          ((hp1.1 s hs).2.2 v).1 k
    unfold coneHeight
    refine max_le (iSup₂_le fun w hw => ?_) (iSup₂_le fun w hw => ?_)
    · rcases hw with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have h := hplus _ hρl harcl k
        rw [mem_Qplus] at h
        exact EReal.coe_le_coe_iff.2 (by linarith)
      · have h := hplus _ hρr harcr k
        rw [mem_Qplus] at h
        exact EReal.coe_le_coe_iff.2 (by linarith)
    · rcases hw with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have h := hminus _ hnρl (by rwa [neg_neg]) k
        rw [mem_Qminus] at h
        exact EReal.coe_le_coe_iff.2 (by linarith)
      · have h := hminus _ hnρr (by rwa [neg_neg]) k
        rw [mem_Qminus] at h
        exact EReal.coe_le_coe_iff.2 (by linarith)
  · obtain ⟨hq0, hinj, hbi, ⟨ρ, hρI, hρ⟩, -⟩ := (hF332 hoff hle hq huse).1
    exact ⟨ρ, ⟨q, hinj, hbi, hq0, hρ⟩, hρI⟩

end AhlbergHoffman.A2.PartF
