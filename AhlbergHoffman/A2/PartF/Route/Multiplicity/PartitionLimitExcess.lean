/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.Multiplicity
public import AhlbergHoffman.A2.PartF.Stmt.Telescoping
public import AhlbergHoffman.A2.PartF.Stmt.ConeMonotone
public import AhlbergHoffman.A2.PartF.Stmt.ConeConfinement
public import AhlbergHoffman.A2.PartF.Route.Multiplicity.CouplingCone
public import AhlbergHoffman.A2.PartF.Route.Multiplicity.CouplingLowering
public import AhlbergHoffman.A2.PartF.Route.Telescoping.ChainHit
public import AhlbergHoffman.A2.PartF.Route.ConeConfinement.Basic
public import AhlbergHoffman.A2.PartE.Infra.Excess.Lowering

/-!
# The crossing excess exceeds `δ₀` after lowering an edge

Let `ω' = p.1 ∈ A^I_{e₀}(H₀)` and `ω = p.2` be the lowering of `ω'` at `e₀` with `ω_{e₀} < t₀ - δ₀ < t₀ < ω'_{e₀}`,
so `d = ω'_{e₀} - ω_{e₀} > δ₀`. A witness `q ∈ Qbi_{0,I}(ω')` through `e₀` stays in `Qbi_{0,I}(ω)`, and
`ω ∈ B_I(0)`. If `y` is a first return of `ω`, the canonical rays `G_α(y; ω)` and `G_{-β}(y; ω)` lie in the
cones `Q^±(y, H₀ + 2)` which miss `K₁(0)`, so they avoid `e₀ ∋ 0` and
`T_ω(y, w^±) = T_{ω'}(y, w^±)`, whereas `e₀` lies on the segment `q[w⁻, w⁺]` (`w^± ∉ K₁(0)`), a
segment of a bigeodesic of `ω'`, so `T_ω(w⁻, w⁺) = T_{ω'}(w⁻, w⁺) - d`. Hence
`Δ^ω(y; w⁻, w⁺) = Δ^{ω'}(y; w⁻, w⁺) + d ≥ d > δ₀`, and by the crossing identity the excess is at least `Δ^ω`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux

namespace MultiplicityAux

/-- `0 ∈ K₁(0)`. -/
theorem zero_mem_boxK_one : (0 : Vertex) ∈ boxK 1 (0 : Vertex) := by
  simp [mem_boxK, mem_cubeK]

/-- A ray avoiding `K₁(0)` never traverses an edge at `0`. -/
theorem step_ne_of_avoids_boxK {g : ℕ → Vertex} (hg : ∀ k, g k ∉ boxK 1 (0 : Vertex)) {e₀ : Edge}
    (h0 : (0 : Vertex) ∈ (e₀ : Sym2 Vertex)) (n : ℕ) : s(g n, g (n + 1)) ≠ (e₀ : Sym2 Vertex) := by
  intro h
  rw [← h, Sym2.mem_iff] at h0
  rcases h0 with h0 | h0
  · exact hg n (h0 ▸ zero_mem_boxK_one)
  · exact hg (n + 1) (h0 ▸ zero_mem_boxK_one)

/-- Passage times along a ray of `ω` avoiding `e₀` agree for `ω' ≥ ω` equal to `ω` off `e₀`. -/
theorem passageTime_eq_of_ray_avoids {ω ω' : Config} {e₀ : Edge}
    (hoff : ∀ f : Edge, f ≠ e₀ → ω f = ω' f) (hle : ω e₀ ≤ ω' e₀) {g : ℕ → Vertex} (hg : IsRay ω g)
    (hav : ∀ n : ℕ, s(g n, g (n + 1)) ≠ (e₀ : Sym2 Vertex)) (k : ℕ) :
    passageTime ω' (g 0) (g k) = passageTime ω (g 0) (g k) := by
  have hmono : ∀ e, ω e ≤ ω' e := fun e => by
    by_cases he : e = e₀
    · subst he
      exact hle
    · exact (hoff e he).le
  have hg' : IsRay ω' g :=
    (Bigeo.Part1.isGeodesic_of_le_of_eq_on ω ω' hmono).2.1 g hg fun n e hne =>
      (hoff e fun hee => hav n (by rw [← hne, hee])).symm
  have hr := (R418.Exist.isRay_iff ω g).1 hg
  have hr' := (R418.Exist.isRay_iff ω' g).1 hg'
  have h1 := hr.2 0 k
  have h2 := hr'.2 0 k
  simp only [zero_add] at h1 h2
  have hsum : ∑ j ∈ Finset.range k, R418.Exist.wt ω' (g j) (g (j + 1)) =
      ∑ j ∈ Finset.range k, R418.Exist.wt ω (g j) (g (j + 1)) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have hadj := hr.1 j
    simp only [R418.Exist.wt, hadj, ↓reduceDIte]
    exact congrArg (fun t : NNReal => (t : ℝ))
      (hoff ⟨s(g j, g (j + 1)), hadj⟩ fun h => hav j (congrArg Subtype.val h)).symm
  exact NNReal.coe_injective (by rw [h1, h2, hsum])

/-- Lowering `e₀` on a segment of a bigeodesic of `ω'` through `e₀` lowers its passage time by `ω'_{e₀} - ω_{e₀}`. -/
theorem passageTime_lowered_of_bigeodesic {ω ω' : Config} {e₀ : Edge} (hm : IsMetricConfig ω')
    (hoff : ∀ f : Edge, f ≠ e₀ → ω f = ω' f) (hle : ω e₀ ≤ ω' e₀) {q : ℤ → Vertex}
    (hq : IsBigeodesic ω' q) {n : ℤ} (hn : s(q n, q (n + 1)) = (e₀ : Sym2 Vertex)) {a b : ℕ}
    (hb : -(b : ℤ) ≤ n) (ha : n + 1 ≤ a) :
    (passageTime ω (q (-(b : ℤ))) (q a) : ℝ) =
      passageTime ω' (q (-(b : ℤ))) (q a) - ((ω' e₀ : ℝ) - ω e₀) := by
  have hω : ω = Function.update ω' e₀ (ω e₀) := eq_lowerEdge_of_eq_off hoff
  have hray : (fun k : ℕ => q (-(b : ℤ) + k)) ∈ rays ω' (q (-(b : ℤ))) :=
    ⟨by simp, hq (-(b : ℤ))⟩
  obtain ⟨i, hi⟩ : ∃ i : ℕ, (i : ℤ) = n + b := ⟨(n + b).toNat, by omega⟩
  have hedge : s((fun k : ℕ => q (-(b : ℤ) + k)) i, (fun k : ℕ => q (-(b : ℤ) + k)) (i + 1)) =
      (e₀ : Sym2 Vertex) := by
    have e1 : -(b : ℤ) + (i : ℤ) = n := by omega
    have e2 : -(b : ℤ) + ((i + 1 : ℕ) : ℤ) = n + 1 := by push_cast; omega
    simp only [e1, e2]
    exact hn
  have hmi : i + 1 ≤ a + b := by omega
  have h := PartE.passageTime_update_ray_of_edge hm hle hray hedge hmi
  have e3 : -(b : ℤ) + ((a + b : ℕ) : ℤ) = a := by push_cast; omega
  simp only [e3] at h
  have hs : (passageTime ω (q (-(b : ℤ))) (q a) : ℝ) =
      passageTime (Function.update ω' e₀ (ω e₀)) (q (-(b : ℤ))) (q a) := by rw [← hω]
  rw [hs]
  exact h

/-- The triangle excess after lowering: `Δ^ω = Δ^{ω'} + d > δ`. -/
theorem triExcess_gt_of_lowered {ω ω' : Config} {y wm wp : Vertex} {d δ : ℝ}
    (h1 : passageTime ω y wp = passageTime ω' y wp) (h2 : passageTime ω y wm = passageTime ω' y wm)
    (h3 : (passageTime ω wm wp : ℝ) = passageTime ω' wm wp - d) (hd : δ < d) :
    δ < triExcess ω y wm wp := by
  unfold triExcess
  have htri := R418.passageTime_tri ω' wm y wp
  have hsymm := R418.passageTime_comm ω' wm y
  rw [h1, h2, h3]
  linarith

/-- Index bounds: the edge `{q n, q (n + 1)} ∋ 0` of an injective path with `q 0 = 0` lies between `q (-b)` and `q a`
when `q (-b)` and `q a` are outside `K₁(0)`. -/
theorem edge_index_bounds {q : ℤ → Vertex} (hinj : Function.Injective q) (hq0 : q 0 = 0) {e₀ : Edge}
    (h0 : (0 : Vertex) ∈ (e₀ : Sym2 Vertex)) {n : ℤ} (hn : s(q n, q (n + 1)) = (e₀ : Sym2 Vertex))
    {a b : ℕ} (ha : q a ∉ boxK 1 (0 : Vertex)) (hb : q (-(b : ℤ)) ∉ boxK 1 (0 : Vertex)) :
    -(b : ℤ) ≤ n ∧ n + 1 ≤ a := by
  have ha0 : a ≠ 0 := fun h => ha (by rw [h, Nat.cast_zero, hq0]; exact zero_mem_boxK_one)
  have hb0 : b ≠ 0 := fun h => hb (by rw [h, Nat.cast_zero, neg_zero, hq0]; exact zero_mem_boxK_one)
  rw [← hn, Sym2.mem_iff] at h0
  rcases h0 with h | h
  · have : n = 0 := hinj (by rw [← h, hq0])
    omega
  · have : n + 1 = 0 := hinj (by rw [← h, hq0])
    omega

end MultiplicityAux

open MultiplicityAux

/-- **The crossing excess exceeds `δ₀` after lowering `e₀`.** Extra inputs: the canonical rays lie in the cones, used with
cone separation. The covariant event family is not needed: the excess is `crossingSum` at the first return by definition and the
crossing identity gives the inequality. -/
theorem Route.F335 (hF310 : Stmt.F310) (hF311 : Stmt.F311) (hF312 : Stmt.F312) (hF313 : Stmt.F313)
    (hF332 : Stmt.F332) (hF334 : Stmt.F334) (hF250 : Stmt.F250) (hF238 : Stmt.F238) (hF239 : Stmt.F239) :
    Stmt.F335 := by
  intro P _ hP μ hμ Q hQ C hC J hJ t₀ δ₀ γ hc α β hαβ H₀ hH₀ e₀ h0 B hB hB0 ν hν₁ hν₂ hag
  have hH : (1 : ℝ) ≤ H₀ + 2 := by linarith
  obtain ⟨hαQ, hαarc, hβQ, hβarc, -⟩ := id hαβ
  have hnβ : -β ∈ Q := ConeConfinementAux.neg_mem_slopeNet hQ hβQ
  have hgoodQ : ∀ᵐ ω ∂P, ∀ s ∈ Q, PartE.IsFixedSlopeGood (C.G s) s ω := by
    rw [ae_ball_iff hQ.2.1]
    intro s hs
    filter_upwards [ae_isMetricConfig P hP, (hC s (hQ.1 hs)).1.1.2.1,
      PartA.ae_fixed_slope_unique P hP (hC s (hQ.1 hs)).1] with ω hm hr hf
    exact ⟨hm, hr, hf⟩
  have hsnd0 : ∀ᵐ ω ∂P, (ω ∈ B 0 ↔ coneHeight C J ω 0 ≤ ((H₀ + 2 : ℝ) : EReal) ∧
        (bigeoSlopes ω 0 ∩ J.openBin μ α β).Nonempty) ∧
      (∀ x ∈ horizLattice (H₀ + 2), ω ∈ B x → ∃ y : Vertex, IsFirstReturn (H₀ + 2) B x ω y ∧
        ((ell (H₀ + 2) : ℕ) : ℤ) ≤ y.1 - x.1) ∧
      (∀ x ∈ horizLattice (H₀ + 2), ω ∈ B x → ∀ y : Vertex, IsFirstReturn (H₀ + 2) B x ω y →
        ∀ q ∈ Qbi₀ ω x (J.openBin μ α β),
          ∃ w : Vertex, w ∈ range (C.G α ω y) ∧ w ∈ range (fun n : ℕ => q n) ∧ w ∉ boxK 1 x) ∧
      (∀ x ∈ horizLattice (H₀ + 2), ω ∈ B x → ∀ y : Vertex, IsFirstReturn (H₀ + 2) B x ω y →
        ∀ q ∈ Qbi₀ ω x (J.openBin μ α β),
          ∃ w : Vertex, w ∈ range (C.G (-β) ω y) ∧ w ∈ range (fun n : ℕ => q (-(n : ℤ))) ∧ w ∉ boxK 1 x) ∧
      (∀ (x y : Vertex) (q : ℤ → Vertex), q 0 = x → IsBigeodesic ω q →
        ∀ wp wm : Vertex, wp ∈ range (C.G α ω y) → wp ∈ range (fun n : ℕ => q n) →
        wm ∈ range (C.G (-β) ω y) → wm ∈ range (fun n : ℕ => q (-(n : ℤ))) →
        crossingSum C α β ω x y =
            triExcess ω y wm wp + bDefect ω (C.B α ω) x wp + bDefect ω (C.B (-β) ω) x wm ∧
          0 ≤ triExcess ω y wm wp ∧ 0 ≤ bDefect ω (C.B α ω) x wp ∧ 0 ≤ bDefect ω (C.B (-β) ω) x wm) ∧
      (∀ s ∈ Q, PartE.IsFixedSlopeGood (C.G s) s ω) ∧
      (∀ z : Vertex, ∀ H : ℝ, coneHeight C J ω z ≤ (H : EReal) → ∀ g ∈ rays ω z,
        ∀ ρ ∈ slopeSet P ∩ J.arc μ, BusemannLinearTo ω g ρ → ∀ k, g k ∈ Qplus z H) ∧
      (∀ z : Vertex, ∀ H : ℝ, coneHeight C J ω z ≤ (H : EReal) → ∀ g ∈ rays ω z,
        ∀ ρ ∈ slopeSet P, -ρ ∈ J.arc μ → BusemannLinearTo ω g ρ → ∀ k, g k ∈ Qminus z H) := by
    filter_upwards [hB0, hF310 P hP hH hB, hF311 P hP hμ hQ hC hJ hαβ hH hB,
      hF312 P hP hμ hQ hC hJ hαβ hH hB,
      hF313 P hP hC (hQ.1 hαQ) (hQ.1 hnβ), hgoodQ, hF238 P hP hμ hQ hC hJ, hF239 P hP hμ hQ hC hJ] with
      ω h1 h2 h3 h4 h5 h6 h7 h8
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  have hsnd := ae_snd_of_map_eq hν₂ hsnd0
  have hfst := ae_fst_of_map_eq hν₁ (ae_isMetricConfig P hP)
  filter_upwards [hF334 P hP hμ hQ hC hJ hc hαβ hH₀ h0 hν₁ hν₂ hag, hag, hsnd, hfst] with
    p hp334 hagp hsndp hmetp
  intro hA hlow
  obtain ⟨hB0p, hF310p, hF311p, hF312p, hF313p, hgoodp, h238p, h239p⟩ := hsndp
  have h334 := hp334 hA hlow
  obtain ⟨⟨ht, hcone⟩, q, hq, huse⟩ := hA
  have hδ : 0 < δ₀ := hc.2.1
  have hoff : ∀ f : Edge, f ≠ e₀ → p.2 f = p.1 f := fun f hf => (hagp f hf).symm
  have hle : p.2 e₀ ≤ p.1 e₀ := by
    rw [← NNReal.coe_le_coe]
    linarith
  have hdelta : δ₀ < (p.1 e₀ : ℝ) - p.2 e₀ := by linarith
  have hωB : p.2 ∈ B 0 := hB0p.2 h334
  have h0Λ : (0 : Vertex) ∈ horizLattice (H₀ + 2) := TelescopingAux.zero_mem_horizLattice _
  refine ⟨hωB, ?_, ?_⟩
  · obtain ⟨y, hy, -⟩ := hF310p 0 h0Λ hωB
    exact ⟨crossingSum C α β p.2 0 y, fun _ => ⟨y, hy, rfl⟩, fun hn => absurd hωB hn⟩
  · intro v hv
    obtain ⟨y, hy, hvy⟩ := hv.1 hωB
    have hyΛ : y ∈ horizLattice (H₀ + 2) := hy.1
    have hy1 : (0 : Vertex).1 < y.1 := hy.2.1
    have hωBy : p.2 ∈ B y := hy.2.2.1
    have hℓ : ((ell (H₀ + 2) : ℕ) : ℤ) ≤ y.1 - (0 : Vertex).1 :=
      TelescopingAux.ell_le_sub_of_lt h0Λ hyΛ hy1
    have hy2 : y.2 = (0 : Vertex).2 := TelescopingAux.snd_eq_zero_of_mem_horizLattice hyΛ
    obtain ⟨-, h250⟩ := hF250 hH hy2 hℓ
    have hcy : coneHeight C J p.2 y ≤ ((H₀ + 2 : ℝ) : EReal) := ((hB y hyΛ).2.1 hωBy).1
    have hgα := hgoodp α hαQ
    have hgβ := hgoodp (-β) hnβ
    have hQplus : ∀ k, C.G α p.2 y k ∈ Qplus y (H₀ + 2) :=
      h238p y (H₀ + 2) hcy _ (hgα.2.1 y) α ⟨hQ.1 hαQ, hαarc⟩ (hgα.2.2 y).1
    have hQminus : ∀ k, C.G (-β) p.2 y k ∈ Qminus y (H₀ + 2) :=
      h239p y (H₀ + 2) hcy _ (hgβ.2.1 y) (-β) (hQ.1 hnβ) (by rwa [neg_neg]) (hgβ.2.2 y).1
    have havα : ∀ k, C.G α p.2 y k ∉ boxK 1 (0 : Vertex) := fun k hk => by
      have : C.G α p.2 y k ∈ (Qplus y (H₀ + 2) ∪ Qminus y (H₀ + 2)) ∩ boxK 1 (0 : Vertex) :=
        ⟨Or.inl (hQplus k), hk⟩
      rw [h250] at this
      exact this
    have havβ : ∀ k, C.G (-β) p.2 y k ∉ boxK 1 (0 : Vertex) := fun k hk => by
      have : C.G (-β) p.2 y k ∈ (Qplus y (H₀ + 2) ∪ Qminus y (H₀ + 2)) ∩ boxK 1 (0 : Vertex) :=
        ⟨Or.inr (hQminus k), hk⟩
      rw [h250] at this
      exact this
    have hqω : q ∈ Qbi p.2 0 (J.openBin μ α β) [] := (hF332 hoff hle hq huse).1
    obtain ⟨wp, hwp1, hwp2, hwp3⟩ := hF311p 0 h0Λ hωB y hy q hqω
    obtain ⟨wm, hwm1, hwm2, hwm3⟩ := hF312p 0 h0Λ hωB y hy q hqω
    obtain ⟨hcs, -, hd1, hd2⟩ := hF313p 0 y q hqω.1 hqω.2.2.1 wp wm hwp1 hwp2 hwm1 hwm2
    obtain ⟨k, hk⟩ := hwp1
    obtain ⟨l, hl⟩ := hwm1
    have hT1 : passageTime p.2 y wp = passageTime p.1 y wp := by
      rw [← hk]
      have := passageTime_eq_of_ray_avoids hoff hle (hgα.2.1 y).2 (step_ne_of_avoids_boxK havα h0) k
      rw [(hgα.2.1 y).1] at this
      exact this.symm
    have hT2 : passageTime p.2 y wm = passageTime p.1 y wm := by
      rw [← hl]
      have := passageTime_eq_of_ray_avoids hoff hle (hgβ.2.1 y).2 (step_ne_of_avoids_boxK havβ h0) l
      rw [(hgβ.2.1 y).1] at this
      exact this.symm
    obtain ⟨a, ha⟩ := hwp2
    obtain ⟨b, hb⟩ := hwm2
    obtain ⟨n, hn⟩ := huse
    have hbd := edge_index_bounds hqω.2.1 hqω.1 h0 hn (a := a) (b := b)
      (by rw [show q a = wp from ha]; exact hwp3) (by rw [show q (-(b : ℤ)) = wm from hb]; exact hwm3)
    have hT3 := passageTime_lowered_of_bigeodesic hmetp hoff hle hq.2.2.1 hn hbd.1 hbd.2
    rw [show q a = wp from ha, show q (-(b : ℤ)) = wm from hb] at hT3
    have hlt := triExcess_gt_of_lowered hT1 hT2 hT3 hdelta
    rw [hvy, hcs]
    linarith

end AhlbergHoffman.A2.PartF
