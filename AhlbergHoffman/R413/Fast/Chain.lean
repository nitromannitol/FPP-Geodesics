/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R413.Fast.Conn

/-!
# Concatenation along good oriented paths

* `exists_chain`: along an oriented path of `t` steps of good sites, the trials and connector
  tests concatenate to a walk from the start window of `0` with defect at most
  `-(t + 1) 3εs/4 + t εs/4`;
* `OK.false_of_sites`: if the site events are local, separated in residue classes, and fail with
  probability at most `2^{-16K²}`, then oriented percolation (`measure_orientedGood_ge`) gives such
  walks of every length with probability `1/2`, contradicting the shape theorem at the finitely
  many possible starting points. This is the contradiction at the end of the proof of the
  fast-crossing lemma.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set SimpleGraph Filter Topology
open scoped NNReal ENNReal

namespace AhlbergHoffman.R413

open AhlbergHoffman.Bridge AhlbergHoffman.Planar AhlbergHoffman.Convex

namespace FP

variable {Θ : FP} {m₀ a ε : ℝ} {M : ℝ≥0} {RU : ℕ}

/-- **The chain** along an oriented good path. -/
theorem exists_chain {ω : Config} {t : ℕ} {γ : ℕ → ℤ × ℤ} (h0 : γ 0 = 0)
    (hs : ∀ i < t, OStep (γ i) (γ (i + 1))) (hG : ∀ i ≤ t, ω ∈ Θ.site m₀ a ε M RU (γ i)) :
    ∀ t' ≤ t, ∃ p ∈ Θ.winS 0, ∃ q ∈ Θ.winE (γ t'), UTest (badSet M ω) RU q ∧
      ∃ w : grid.Walk p q, (walkCost ω w : ℝ) ≤ linZ m₀ a Θ.b q - linZ m₀ a Θ.b p -
        (t' + 1) * (3 * ε * Θ.s / 4) + t' * (ε * Θ.s / 4) := by
  intro t' ht'
  induction t' with
  | zero =>
    obtain ⟨⟨htr, -⟩, -⟩ := hG 0 (Nat.zero_le _)
    obtain ⟨p, q, w, -, hp, hq, -, hUq, hc⟩ := htr
    rw [h0] at hp hq ⊢
    exact ⟨p, hp, q, hq, hUq, w, by push_cast; linarith⟩
  | succ t' ih =>
    obtain ⟨p, hp, q, hq, hUq, w, hw⟩ := ih (by omega)
    obtain ⟨⟨-, hc1⟩, hc2⟩ := hG t' (by omega)
    obtain ⟨⟨htr, -⟩, -⟩ := hG (t' + 1) ht'
    obtain ⟨p', q', w', -, hp', hq', hUp', hUq', hc'⟩ := htr
    have hconn : ∀ p'' ∈ Θ.winS (γ (t' + 1)), UTest (badSet M ω) RU p'' →
        ∃ κ : grid.Walk q p'', (walkCost ω κ : ℝ) ≤
          linZ m₀ a Θ.b p'' - linZ m₀ a Θ.b q + ε * Θ.s / 4 := by
      intro p'' hp'' hU''
      rcases hs t' (by omega) with he | he
      · rw [he] at hp''
        obtain ⟨κ, -, hκ⟩ := hc1 q p'' hq hp'' hUq hU''
        exact ⟨κ, hκ⟩
      · rw [he] at hp''
        obtain ⟨κ, -, hκ⟩ := hc2 q p'' hq hp'' hUq hU''
        exact ⟨κ, hκ⟩
    obtain ⟨κ, hκ⟩ := hconn p' hp' hUp'
    refine ⟨p, hp, q', hq', hUq', (w.append κ).append w', ?_⟩
    rw [AhlbergHoffman.Glue.walkCost_append, AhlbergHoffman.Glue.walkCost_append,
      NNReal.coe_add, NNReal.coe_add]
    push_cast
    linarith

/-- A finite set containing the start window of the origin. -/
noncomputable def win0 (Θ : FP) : Finset (ℤ × ℤ) :=
  Finset.Icc (-(Θ.hw : ℤ), -⌈Θ.S / 4 + 3 * Θ.hw⌉) ((Θ.hw : ℤ), ⌈Θ.S / 4 + 3 * Θ.hw⌉)

theorem mem_win0 (hb : |Θ.b| ≤ 1) {p : ℤ × ℤ} (hp : p ∈ Θ.winS 0) : p ∈ Θ.win0 := by
  obtain ⟨hp1, hp2⟩ := hp
  have hX0 : Θ.X 0 = 0 := by simp [X]
  have hc0 : Θ.cen 0 = 0 := by simp [cen]
  rw [hX0, sub_zero] at hp1
  rw [hc0, sub_zero] at hp2
  have a1 := abs_cast_le_of_abs_le hp1
  have e : (p.2 : ℝ) = rc Θ.b p + Θ.b * p.1 := by simp only [rc]; ring
  have a2 : |(p.2 : ℝ)| ≤ Θ.S / 4 + 3 * Θ.hw := by
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have : |Θ.b| * |(p.1 : ℝ)| ≤ 1 * Θ.hw := by gcongr
    linarith
  have a3 := (le_abs_self _).trans (a2.trans (Int.le_ceil (Θ.S / 4 + 3 * Θ.hw)))
  have a4 := (neg_abs_le _).trans' (neg_le_neg (a2.trans (Int.le_ceil (Θ.S / 4 + 3 * Θ.hw))))
  rw [abs_le] at hp1
  simp only [win0, Finset.mem_Icc, Prod.le_def]
  refine ⟨⟨by omega, by exact_mod_cast a4⟩, ⟨by omega, by exact_mod_cast a3⟩⟩

/-- The translate of `shapeBad` to the origin `p`. -/
def shapeBadAt (μ : PlaneNorm) (κ R : ℝ) (p : ℤ × ℤ) : Set Config :=
  {ω | ∃ z : ℤ × ℤ, R ≤ ‖toPlane z‖ ∧
    κ * ‖toPlane z‖ < |(passageTime ω p (z + p) : ℝ) - μ.1 (toPlane z)|}

theorem shapeBadAt_eq (μ : PlaneNorm) (κ R : ℝ) (p : ℤ × ℤ) :
    shapeBadAt μ κ R p = (fun ω : Config => ω ∘ edgeShift p) ⁻¹' shapeBad μ κ R := by
  ext ω
  simp only [shapeBadAt, shapeBad, mem_preimage, mem_ofPred_eq, passageTime_shift]

/-- **The contradiction in the proof of the fast-crossing lemma.** -/
theorem OK.false_of_sites {P : Measure Config} [IsProbabilityMeasure P] {F : Measure ℝ≥0}
    [IsProbabilityMeasure F] (hP : IsIIDWeights P F) {μ : PlaneNorm} (hμ : IsShapeNorm P μ)
    (h : Θ.OK) (ha : a = aLeft μ.1 Θ.b ∨ a = aRight μ.1 Θ.b) (hε : 0 < ε) {K : ℕ} (hK : 1 ≤ K)
    (hT : ∀ v w : ℤ × ℤ, v ≠ w → v.1 % (K : ℤ) = w.1 % (K : ℤ) → v.2 % (K : ℤ) = w.2 % (K : ℤ) →
      Disjoint (Θ.T v) (Θ.T w))
    (hG : ∀ v, MeasurableSet[csig (Θ.T v)] (Θ.site (μ.1 (dirVec Θ.b)) a ε M RU v))
    (hζ : ∀ v, P (Θ.site (μ.1 (dirVec Θ.b)) a ε M RU v)ᶜ ≤ (2⁻¹ : ℝ≥0∞) ^ (16 * K ^ 2)) :
    False := by
  obtain ⟨hs1, hhw, hd, hS, hA, hb⟩ := h.facts
  set m₀ := μ.1 (dirVec Θ.b) with hm₀
  have hperc := measure_orientedGood_ge hP hK _ Θ.T hT hG hζ
  set L₁ : ℝ := 2 * (Θ.n + Θ.d) + 2 * Θ.S + 8 * Θ.s with hL₁
  have hL₁pos : 0 < L₁ := by have := h.S_pos; positivity
  set κ : ℝ := ε * Θ.s / (4 * L₁) with hκ
  have hκpos : 0 < κ := by positivity
  -- the good event is contained in finitely many translated shape failures
  have hsub : ∀ t : ℕ, {ω | OrientedGood (fun v => ω ∈ Θ.site m₀ a ε M RU v) t} ⊆
      ⋃ p ∈ Θ.win0, shapeBadAt μ κ t p := by
    intro t ω ⟨γ, h0, hst, hgood⟩
    obtain ⟨p, hp, q, hq, -, w, hw⟩ := exists_chain h0 hst hgood t le_rfl
    refine mem_iUnion₂.2 ⟨p, mem_win0 hb hp, q - p, ?_⟩
    obtain ⟨l1, l2, l3⟩ := level_of_oStep h0 hst t le_rfl
    obtain ⟨hq1, hq2⟩ := hq
    obtain ⟨hp1, hp2⟩ := hp
    have hX0 : Θ.X 0 = 0 := by simp [X]
    have hc0 : Θ.cen 0 = 0 := by simp [cen]
    rw [hX0, sub_zero] at hp1
    rw [hc0, sub_zero] at hp2
    have hXt : Θ.X (γ t) = t * (Θ.n + Θ.d) := by simp only [X, l3]
    rw [hXt] at hq1
    have a1 := abs_cast_le_of_abs_le hp1
    have a2 := abs_cast_le_of_abs_le hq1
    push_cast at a1 a2
    rw [abs_le] at a1 a2 hp2 hq2
    have hcen : |Θ.cen (γ t)| ≤ 2 * t * Θ.S := by
      simp only [cen]
      rw [abs_mul, abs_mul, h.abs_σ, one_mul, abs_of_pos h.S_pos]
      have : |((γ t).1 : ℝ) + 2 * (γ t).2| ≤ 2 * t := by
        have e1 : (0 : ℝ) ≤ (γ t).1 := by exact_mod_cast l1
        have e2 : (0 : ℝ) ≤ (γ t).2 := by exact_mod_cast l2
        have e3 : ((γ t).1 : ℝ) + (γ t).2 = t := by exact_mod_cast l3
        rw [abs_of_nonneg (by linarith)]; linarith
      exact mul_le_mul_of_nonneg_right this h.S_pos.le
    rw [abs_le] at hcen
    obtain ⟨hc1, hc2⟩ := hcen
    obtain ⟨hp2a, hp2b⟩ := hp2
    obtain ⟨hq2a, hq2b⟩ := hq2
    obtain ⟨a1a, a1b⟩ := a1
    obtain ⟨a2a, a2b⟩ := a2
    have ht0 : (0 : ℝ) ≤ t := by positivity
    have hn0 : (0 : ℝ) ≤ Θ.n := by positivity
    have hd0 : (0 : ℝ) ≤ Θ.d := by positivity
    have htnd : (0 : ℝ) ≤ t * (Θ.n + Θ.d) := by positivity
    -- the displacement
    have hΔ1 : (q.1 : ℝ) - p.1 ≥ t * (Θ.n + Θ.d) + Θ.n - 2 * Θ.hw := by linarith
    have hΔ1' : (q.1 : ℝ) - p.1 ≤ t * (Θ.n + Θ.d) + Θ.n + 2 * Θ.hw := by linarith
    have hΔr : |rc Θ.b q - rc Θ.b p| ≤ 2 * t * Θ.S + Θ.S / 2 + 4 * Θ.hw := by
      rw [abs_le]; constructor <;> linarith
    have hnorm : ‖toPlane (q - p)‖ ≤ (t + 1) * L₁ := by
      rw [toPlane_sub]
      refine (norm_le_abs_add_abs _).trans ?_
      simp only [PiLp.sub_apply, toPlane_apply_zero, toPlane_apply_one]
      have e : (q.2 : ℝ) - p.2 = (rc Θ.b q - rc Θ.b p) + Θ.b * ((q.1 : ℝ) - p.1) := by
        simp only [rc]; ring
      rw [e]
      have t1 : |(q.1 : ℝ) - p.1| ≤ t * (Θ.n + Θ.d) + Θ.n + 2 * Θ.hw := by
        rw [abs_le]; constructor <;> linarith
      have t3 : |Θ.b * ((q.1 : ℝ) - p.1)| ≤ t * (Θ.n + Θ.d) + Θ.n + 2 * Θ.hw := by
        rw [abs_mul]
        calc |Θ.b| * |(q.1 : ℝ) - p.1| ≤ 1 * (t * (Θ.n + Θ.d) + Θ.n + 2 * Θ.hw) := by gcongr
          _ = _ := one_mul _
      have t4 := abs_add_le (rc Θ.b q - rc Θ.b p) (Θ.b * ((q.1 : ℝ) - p.1))
      rw [hL₁]
      have : 0 ≤ (t : ℝ) * Θ.s := by positivity
      have : 0 ≤ (t : ℝ) * Θ.S := mul_nonneg ht0 h.S_pos.le
      have hS0 := h.S_pos
      linarith
    have hnormlow : (t : ℝ) ≤ ‖toPlane (q - p)‖ := by
      have := (toPlane_apply_le_norm (q - p)).1
      simp only [Prod.fst_sub] at this
      push_cast at this
      refine le_trans ?_ ((le_abs_self _).trans this)
      have : (t : ℝ) ≤ t * (Θ.n + Θ.d) := by
        have : (1 : ℝ) ≤ Θ.n + Θ.d := by linarith
        nlinarith
      linarith
    refine ⟨hnormlow, ?_⟩
    have hT : (passageTime ω p (q - p + p) : ℝ) ≤ walkCost ω w := by
      rw [sub_add_cancel]; exact_mod_cast AhlbergHoffman.Glue.passageTime_le ω w
    have hsupp : linZ m₀ a Θ.b q - linZ m₀ a Θ.b p ≤ μ.1 (toPlane (q - p)) := by
      have e : linZ m₀ a Θ.b q - linZ m₀ a Θ.b p = suppFun μ.1 Θ.b a (toPlane (q - p)) := by
        rw [suppFun_apply, linZ_sub]
        simp only [toPlane_apply_zero, toPlane_apply_one, Prod.fst_sub, Prod.snd_sub, rc, hm₀]
        push_cast; ring
      rw [e]
      rcases ha with rfl | rfl
      · exact suppFun_aLeft_le _ _
      · exact suppFun_aRight_le _ _
    have hgap : κ * ‖toPlane (q - p)‖ ≤ (t + 1) * (ε * Θ.s / 4) := by
      calc κ * ‖toPlane (q - p)‖ ≤ κ * ((t + 1) * L₁) := mul_le_mul_of_nonneg_left hnorm hκpos.le
        _ = (t + 1) * (ε * Θ.s / 4) := by rw [hκ]; field_simp
    have hεs : 0 < ε * Θ.s := by positivity
    rw [lt_abs]
    right
    nlinarith
  -- probabilities
  have hle : ∀ t : ℕ, (2⁻¹ : ℝ≥0∞) ≤ Θ.win0.card * P (shapeBad μ κ t) := by
    intro t
    refine (hperc t).trans ((measure_mono (hsub t)).trans ?_)
    refine (measure_biUnion_finset_le _ _).trans ?_
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun p _ => ?_
    rw [shapeBadAt_eq, measure_preimage_comp_edgeShift hP]
  have hlim := (tendsto_measure_shapeBad hμ hκpos).comp tendsto_natCast_atTop_atTop
  have hlim' := ENNReal.Tendsto.const_mul hlim (Or.inr (ENNReal.natCast_ne_top Θ.win0.card))
  rw [mul_zero] at hlim'
  obtain ⟨t, ht⟩ := (hlim'.eventually (gt_mem_nhds (show (0 : ℝ≥0∞) < 2⁻¹ by norm_num))).exists
  exact absurd (hle t) (not_le.2 ht)

end FP

end AhlbergHoffman.R413
