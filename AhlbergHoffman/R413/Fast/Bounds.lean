/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R413.Fast.Chain

/-!
# The failure probability of a site

* `exists_sqrt_bound`: `C s^k 2^{-⌊√s⌋} → 0`; it controls the hole requirement with
  `h = ⌊√s⌋` in a polynomial window (one may also take `h = ⌈√s⌉`);
* `OK.reg_subset_box`, `OK.card_box_le`: the site region lies in a box with `O(n²)` vertices;
* `OK.measure_strips_le`: the `N` parallel strip trials all fail with probability at most
  `(1 - p₀)^N` (independence of disjoint strips);
* `OK.measure_site_compl_le`: a site fails with probability at most six times a common bound on
  the hole failure, the strip failure and the failure of the connector lemma for both connectors.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set SimpleGraph Filter Topology
open scoped NNReal ENNReal

namespace AhlbergHoffman.R413

open AhlbergHoffman.Bridge AhlbergHoffman.Planar AhlbergHoffman.Convex

/-- `C s^k 2^{-⌊√s⌋}` is eventually small. -/
theorem exists_sqrt_bound (C : ℝ) (k : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ s₁ : ℕ, ∀ s ≥ s₁, C * (s : ℝ) ^ k * (1 / 2) ^ (Nat.sqrt s) ≤ c := by
  have ht := tendsto_pow_const_div_const_pow_of_one_lt (2 * k) (r := 2) (by norm_num)
  set A₀ : ℝ := |C| * 4 ^ k + 1 with hA₀
  have hA₀pos : 0 < A₀ := by positivity
  obtain ⟨r₁, hr₁⟩ := eventually_atTop.1 (ht.eventually (Iic_mem_nhds (div_pos hc hA₀pos)))
  refine ⟨max ((r₁ + 1) ^ 2) 1, fun s hs => ?_⟩
  set r := Nat.sqrt s with hr
  have hr1 : r₁ + 1 ≤ r := Nat.le_sqrt'.2 (le_trans (le_max_left _ _) hs)
  have hslt : s < (r + 1) ^ 2 := Nat.lt_succ_sqrt' s
  have hsR : (s : ℝ) ≤ (2 * (r : ℝ)) ^ 2 := by
    have : (s : ℝ) ≤ ((r + 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast hslt.le
    have hr1' : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
    push_cast at this
    nlinarith
  have hpow : (s : ℝ) ^ k ≤ 4 ^ k * (r : ℝ) ^ (2 * k) := by
    calc (s : ℝ) ^ k ≤ ((2 * (r : ℝ)) ^ 2) ^ k := by gcongr
      _ = 4 ^ k * (r : ℝ) ^ (2 * k) := by rw [← pow_mul, mul_pow, pow_mul]; norm_num
  have hlim := hr₁ r (by omega)
  have hhalf : ((1 : ℝ) / 2) ^ r = 1 / 2 ^ r := by rw [div_pow, one_pow]
  have h2r : (0 : ℝ) < 2 ^ r := by positivity
  calc C * (s : ℝ) ^ k * (1 / 2) ^ r ≤ |C| * (4 ^ k * (r : ℝ) ^ (2 * k)) * (1 / 2) ^ r := by
        gcongr
        · exact le_abs_self C
    _ = (|C| * 4 ^ k) * ((r : ℝ) ^ (2 * k) / 2 ^ r) := by rw [hhalf]; ring
    _ ≤ A₀ * (c / A₀) := by
        gcongr
        · linarith
    _ = c := by field_simp

namespace FP

variable {Θ : FP} {m₀ a ε : ℝ} {M : ℝ≥0} {RU : ℕ}

/-- A box containing the site region. -/
noncomputable def box (Θ : FP) (v : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  Finset.Icc (Θ.X v - ⌈(Θ.A + 3) * Θ.n⌉₊, ⌊Θ.b * Θ.X v + Θ.cen v⌋ - (⌈3 * Θ.S + (Θ.A + 3) * Θ.n⌉₊ + 1))
    (Θ.X v + ⌈(Θ.A + 3) * Θ.n⌉₊, ⌊Θ.b * Θ.X v + Θ.cen v⌋ + (⌈3 * Θ.S + (Θ.A + 3) * Θ.n⌉₊ + 1))

theorem OK.reg_subset_box (h : Θ.OK) (v : ℤ × ℤ) : ∀ y ∈ Θ.reg v, y ∈ Θ.box v := by
  rintro y ⟨h1, h2, h3⟩
  have hA := h.hA
  have hn0 : (0 : ℝ) ≤ Θ.n := by positivity
  set L₁ := ⌈(Θ.A + 3) * Θ.n⌉₊
  set L₂ := ⌈3 * Θ.S + (Θ.A + 3) * Θ.n⌉₊
  have hL₁ : (Θ.A + 3) * Θ.n ≤ L₁ := Nat.le_ceil _
  have hL₂ : 3 * Θ.S + (Θ.A + 3) * Θ.n ≤ L₂ := Nat.le_ceil _
  have hx : |(y.1 : ℝ) - Θ.X v| ≤ (Θ.A + 3) * Θ.n := by
    rw [abs_le]; constructor <;> nlinarith
  have hy : |(y.2 : ℝ) - (Θ.b * Θ.X v + Θ.cen v)| ≤ 3 * Θ.S + (Θ.A + 3) * Θ.n := by
    have e : (y.2 : ℝ) - (Θ.b * Θ.X v + Θ.cen v) =
        (rc Θ.b y - Θ.cen v) + Θ.b * ((y.1 : ℝ) - Θ.X v) := by simp only [rc]; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have : |Θ.b| * |(y.1 : ℝ) - Θ.X v| ≤ 1 * ((Θ.A + 3) * Θ.n) := by
      gcongr; exact h.hb
    linarith
  have hf1 := Int.floor_le (Θ.b * Θ.X v + Θ.cen v)
  have hf2 := Int.lt_floor_add_one (Θ.b * Θ.X v + Θ.cen v)
  rw [abs_le] at hx hy
  simp only [box, Finset.mem_Icc, Prod.le_def]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have : ((Θ.X v - L₁ : ℤ) : ℝ) ≤ y.1 := by push_cast; linarith
    exact_mod_cast this
  · have : ((⌊Θ.b * Θ.X v + Θ.cen v⌋ - (L₂ + 1) : ℤ) : ℝ) ≤ y.2 := by push_cast; linarith
    exact_mod_cast this
  · have : (y.1 : ℝ) ≤ ((Θ.X v + L₁ : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  · have : (y.2 : ℝ) ≤ ((⌊Θ.b * Θ.X v + Θ.cen v⌋ + (L₂ + 1) : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this

theorem OK.card_box_le (h : Θ.OK) (v : ℤ × ℤ) :
    ((Θ.box v).card : ℝ) ≤ (2 * Θ.A + 9) * (2 * Θ.A + 11 + 6 * (Θ.S / Θ.n)) * (Θ.n : ℝ) ^ 2 := by
  have hA := h.hA
  have hn1 : (1 : ℝ) ≤ Θ.n := by
    have := h.hd; have := h.hs; exact_mod_cast (show 1 ≤ Θ.n by omega)
  set L₁ := ⌈(Θ.A + 3) * Θ.n⌉₊
  set L₂ := ⌈3 * Θ.S + (Θ.A + 3) * Θ.n⌉₊
  have hcard : (Θ.box v).card = (2 * L₁ + 1) * (2 * (L₂ + 1) + 1) := by
    simp only [box]
    rw [Finset.Icc_prod_def, Finset.card_product, Int.card_Icc, Int.card_Icc]
    have e1 : (Θ.X v + L₁ + 1 - (Θ.X v - L₁)).toNat = 2 * L₁ + 1 := by omega
    have e2 : (⌊Θ.b * Θ.X v + Θ.cen v⌋ + (L₂ + 1) + 1 -
        (⌊Θ.b * Θ.X v + Θ.cen v⌋ - (L₂ + 1))).toNat = 2 * (L₂ + 1) + 1 := by omega
    rw [e1, e2]
  have hL₁ : (L₁ : ℝ) < (Θ.A + 3) * Θ.n + 1 := Nat.ceil_lt_add_one (by positivity)
  have hS0 := h.S_pos
  have hL₂ : (L₂ : ℝ) < 3 * Θ.S + (Θ.A + 3) * Θ.n + 1 := Nat.ceil_lt_add_one (by positivity)
  rw [hcard]
  push_cast
  have hSn : Θ.S = (Θ.S / Θ.n) * Θ.n := by field_simp
  have hq : 0 ≤ Θ.S / Θ.n := by positivity
  set q := Θ.S / Θ.n
  have e1 : 2 * (L₁ : ℝ) + 1 ≤ (2 * Θ.A + 9) * Θ.n := by nlinarith
  have e2 : 2 * ((L₂ : ℝ) + 1) + 1 ≤ (2 * Θ.A + 11 + 6 * q) * Θ.n := by
    rw [hSn] at hL₂; nlinarith
  calc (2 * (L₁ : ℝ) + 1) * (2 * ((L₂ : ℝ) + 1) + 1)
      ≤ ((2 * Θ.A + 9) * Θ.n) * ((2 * Θ.A + 11 + 6 * q) * Θ.n) := by
        gcongr
    _ = _ := by ring

/-- The strip trials of a site all fail with probability at most `(1 - p₀)^N`. -/
theorem OK.measure_strips_le {P : Measure Config} [IsProbabilityMeasure P] {F : Measure ℝ≥0}
    [IsProbabilityMeasure F] (hP : IsIIDWeights P F) (h : Θ.OK) {p₀ : ℝ≥0∞}
    (hfast : p₀ ≤ P (fastEvent m₀ a Θ.b Θ.A Θ.R ε Θ.s Θ.n)) (v : ℤ × ℤ) :
    P (⋂ k ∈ Finset.range Θ.N, (Θ.stripEv m₀ a ε (Θ.anchor v k))ᶜ) ≤ (1 - p₀) ^ Θ.N := by
  rw [measure_biInter_eq_prod hP (Finset.range Θ.N) (fun k => regEdges (Θ.stripReg (Θ.anchor v k)))
    (fun k _ k' _ hkk => disjoint_regEdges (h.disjoint_stripReg hkk)) _ fun k _ => (measurableSet_stripEv _).compl]
  calc ∏ k ∈ Finset.range Θ.N, P (Θ.stripEv m₀ a ε (Θ.anchor v k))ᶜ
      ≤ ∏ _k ∈ Finset.range Θ.N, (1 - p₀) := by
        refine Finset.prod_le_prod fun k _ => ?_
        rw [prob_compl_eq_one_sub (csig_le _ _ (measurableSet_stripEv _))]
        refine tsub_le_tsub_left (hfast.trans ?_) _
        rw [← measure_preimage_comp_edgeShift hP (Θ.anchor v k)]
        exact measure_mono (preimage_fastEvent_subset _)
    _ = (1 - p₀) ^ Θ.N := by rw [Finset.prod_const, Finset.card_range]

/-- **The failure probability of a site.** -/
theorem OK.measure_site_compl_le {P : Measure Config} {μ : PlaneNorm} (h : Θ.OK) {h₀ : ℕ}
    (hRU : RU = 2 * h₀ + 1) (hhw : 2 * h₀ + 1 ≤ Θ.hw) (hspan : 4 * h₀ + 2 < Θ.n)
    (hlip : (|m₀| + 2 * |a|) * (2 * h₀ + 1) * 2 ≤ ε * Θ.s / 4) {β : ℝ≥0∞} (v : ℤ × ℤ)
    (hH : P {ω | ∃ y ∈ Θ.box v, ¬ SmallAt (badSet M ω) h₀ y} ≤ β)
    (hS : P (⋂ k ∈ Finset.range Θ.N, (Θ.stripEv m₀ a ε (Θ.anchor v k))ᶜ) ≤ β)
    (hL4 : ∀ v', (v' = v + (1, 0) ∨ v' = v + (0, 1)) →
      P {ω | ∃ p ∈ Θ.winE v ∪ Θ.winS v', ∃ q ∈ Θ.winE v ∪ Θ.winS v',
        p ∈ usableSet (badSet M ω) ∧ q ∈ usableSet (badSet M ω) ∧
          ω ∉ tubeEvent μ (ε / 8 * Θ.s) (1 * Θ.s) p q} ≤ β)
    (hslope : ∀ v', (v' = v + (1, 0) ∨ v' = v + (0, 1)) → ∀ p ∈ Θ.winE v, ∀ q ∈ Θ.winS v',
      μ.1 (toPlane q - toPlane p) ≤ linZ m₀ a Θ.b q - linZ m₀ a Θ.b p + ε * Θ.s / 8) :
    P (Θ.site m₀ a ε M RU v)ᶜ ≤ 6 * β := by
  set Hb := {ω : Config | ∃ y ∈ Θ.box v, ¬ SmallAt (badSet M ω) h₀ y}
  set L4b : ℤ × ℤ → Set Config := fun v' => {ω | ∃ p ∈ Θ.winE v ∪ Θ.winS v',
    ∃ q ∈ Θ.winE v ∪ Θ.winS v', p ∈ usableSet (badSet M ω) ∧ q ∈ usableSet (badSet M ω) ∧
      ω ∉ tubeEvent μ (ε / 8 * Θ.s) (1 * Θ.s) p q}
  have hsm : ∀ ω, ω ∉ Hb → ∀ y ∈ Θ.reg v, SmallAt (badSet M ω) h₀ y := by
    intro ω hω y hy
    by_contra hns
    exact hω ⟨y, h.reg_subset_box v y hy, hns⟩
  have htr : (Θ.trial m₀ a ε M RU v)ᶜ ⊆ Hb ∪ ⋂ k ∈ Finset.range Θ.N,
      (Θ.stripEv m₀ a ε (Θ.anchor v k))ᶜ := by
    intro ω hω
    by_contra hcon
    simp only [mem_union, not_or, mem_iInter, mem_compl_iff, not_forall, not_not,
      Finset.mem_range] at hcon
    obtain ⟨hHb, k, hk, hst⟩ := hcon
    exact hω (h.trial_of_strip hRU hhw hspan hlip hk hst (hsm ω hHb))
  have hcn : ∀ v', (v' = v + (1, 0) ∨ v' = v + (0, 1)) →
      (Θ.conn m₀ a ε M RU v v')ᶜ ⊆ Hb ∪ L4b v' := by
    intro v' hv' ω hω
    by_contra hcon
    simp only [mem_union, not_or] at hcon
    obtain ⟨hHb, hL⟩ := hcon
    refine hω (h.conn_of_lemma4 (h₀ := h₀) (by omega) hv' (hsm ω hHb) ?_ (hslope v' hv'))
    intro p hp q hq hpC hqC
    by_contra hnt
    exact hL ⟨p, hp, q, hq, hpC, hqC, hnt⟩
  have hsub : (Θ.site m₀ a ε M RU v)ᶜ ⊆ (Hb ∪ ⋂ k ∈ Finset.range Θ.N,
      (Θ.stripEv m₀ a ε (Θ.anchor v k))ᶜ) ∪ (Hb ∪ L4b (v + (1, 0))) ∪ (Hb ∪ L4b (v + (0, 1))) := by
    intro ω hω
    simp only [site, compl_inter, mem_union] at hω
    rcases hω with (hω | hω) | hω
    · exact Or.inl (Or.inl (htr hω))
    · exact Or.inl (Or.inr (hcn _ (Or.inl rfl) hω))
    · exact Or.inr (hcn _ (Or.inr rfl) hω)
  calc P (Θ.site m₀ a ε M RU v)ᶜ ≤ (P Hb + P (⋂ k ∈ Finset.range Θ.N,
        (Θ.stripEv m₀ a ε (Θ.anchor v k))ᶜ)) + (P Hb + P (L4b (v + (1, 0)))) +
        (P Hb + P (L4b (v + (0, 1)))) := by
        refine (measure_mono hsub).trans ?_
        refine (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
          (add_le_add (measure_union_le _ _) (measure_union_le _ _))) (measure_union_le _ _))
    _ ≤ (β + β) + (β + β) + (β + β) := by
        gcongr
        · exact hL4 _ (Or.inl rfl)
        · exact hL4 _ (Or.inr rfl)
    _ = 6 * β := by ring

end FP

namespace FP

variable {Θ : FP} {m₀ a ε : ℝ} {M : ℝ≥0} {RU : ℕ}

theorem toReal_card_mul_le {c h : ℕ} {β : ℝ≥0∞} (hβ : β ≠ ⊤)
    (hc : (c : ℝ) * (16 * (1 / 2) ^ h) ≤ β.toReal) :
    (c : ℝ≥0∞) * (16 * (1 / 2) ^ h) ≤ β := by
  have hfin : (c : ℝ≥0∞) * (16 * (1 / 2) ^ h) ≠ ⊤ := by
    refine ENNReal.mul_ne_top (ENNReal.natCast_ne_top c) (ENNReal.mul_ne_top (by norm_num) ?_)
    exact ENNReal.pow_ne_top (by norm_num)
  rw [← ENNReal.toReal_le_toReal hfin hβ]
  convert hc using 1
  simp [ENNReal.toReal_mul, ENNReal.toReal_pow]

/-- **The hole requirement at one site** (with `h = ⌊√s⌋`). -/
theorem OK.measure_holes_le {P : Measure Config} {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    (hP : IsIIDWeights P F) {θ₀ : ℝ≥0∞} (hNet : NetOK F M θ₀) (h : Θ.OK) {C₀ h₀ : ℕ}
    (hnC : Θ.n ≤ Θ.s ^ C₀) {β : ℝ≥0∞} (hβt : β ≠ ⊤)
    (hsH : (2 * Θ.A + 9) * (2 * Θ.A + 11 + 6 * (12 * Θ.N * (Θ.R + 1))) * 16 *
      (Θ.s : ℝ) ^ (2 * C₀) * (1 / 2) ^ h₀ ≤ β.toReal) (v : ℤ × ℤ) :
    P {ω | ∃ y ∈ Θ.box v, ¬ SmallAt (badSet M ω) h₀ y} ≤ β := by
  calc P {ω | ∃ y ∈ Θ.box v, ¬ SmallAt (badSet M ω) h₀ y}
      ≤ ∑ y ∈ Θ.box v, P {ω : Config | ¬ SmallAt (badSet M ω) h₀ y} := by
        have e : {ω | ∃ y ∈ Θ.box v, ¬ SmallAt (badSet M ω) h₀ y} =
            ⋃ y ∈ Θ.box v, {ω : Config | ¬ SmallAt (badSet M ω) h₀ y} := by
          ext ω; simp
        rw [e]; exact measure_biUnion_finset_le _ _
    _ ≤ ∑ _y ∈ Θ.box v, 16 * (1 / 2 : ℝ≥0∞) ^ h₀ :=
        Finset.sum_le_sum fun y _ => hNet.smallAt hP h₀ y
    _ = ((Θ.box v).card : ℝ≥0∞) * (16 * (1 / 2) ^ h₀) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ β := by
        refine toReal_card_mul_le hβt ?_
        have hcard := h.card_box_le v
        have hA := h.hA
        have hR := h.hR
        have hs1 : 1 ≤ Θ.s := h.hs
        have hn1' : Θ.s ≤ Θ.n := by have := h.hd; omega
        have hn1 : (1 : ℝ) ≤ Θ.n := by exact_mod_cast hs1.trans hn1'
        have hsnR : (Θ.s : ℝ) ≤ Θ.n := by exact_mod_cast hn1'
        have hNR : (0 : ℝ) ≤ 12 * Θ.N * (Θ.R + 1) := by positivity
        have hSn : Θ.S / Θ.n ≤ 12 * Θ.N * (Θ.R + 1) := by
          rw [div_le_iff₀ (by linarith)]
          show 12 * Θ.N * ((Θ.R + 1) * Θ.s) ≤ 12 * Θ.N * (Θ.R + 1) * Θ.n
          nlinarith
        have hn2 : (Θ.n : ℝ) ^ 2 ≤ (Θ.s : ℝ) ^ (2 * C₀) := by
          rw [pow_mul']
          have : (Θ.n : ℝ) ≤ (Θ.s : ℝ) ^ C₀ := by exact_mod_cast hnC
          gcongr
        have hX : 0 ≤ 2 * Θ.A + 9 := by linarith
        have hY : 0 ≤ 2 * Θ.A + 11 + 6 * (12 * Θ.N * (Θ.R + 1)) := by positivity
        have hb1 : ((Θ.box v).card : ℝ) ≤ (2 * Θ.A + 9) *
            (2 * Θ.A + 11 + 6 * (12 * Θ.N * (Θ.R + 1))) * (Θ.s : ℝ) ^ (2 * C₀) := by
          refine hcard.trans ?_
          have h1 : (2 * Θ.A + 9) * (2 * Θ.A + 11 + 6 * (Θ.S / Θ.n)) ≤
              (2 * Θ.A + 9) * (2 * Θ.A + 11 + 6 * (12 * Θ.N * (Θ.R + 1))) :=
            mul_le_mul_of_nonneg_left (by linarith) hX
          calc (2 * Θ.A + 9) * (2 * Θ.A + 11 + 6 * (Θ.S / Θ.n)) * (Θ.n : ℝ) ^ 2
              ≤ (2 * Θ.A + 9) * (2 * Θ.A + 11 + 6 * (12 * Θ.N * (Θ.R + 1))) * (Θ.n : ℝ) ^ 2 :=
                mul_le_mul_of_nonneg_right h1 (by positivity)
            _ ≤ _ := mul_le_mul_of_nonneg_left hn2 (mul_nonneg hX hY)
        have hpos : (0 : ℝ) ≤ 16 * (1 / 2) ^ h₀ := by positivity
        calc ((Θ.box v).card : ℝ) * (16 * (1 / 2) ^ h₀)
            ≤ (2 * Θ.A + 9) * (2 * Θ.A + 11 + 6 * (12 * Θ.N * (Θ.R + 1))) *
                (Θ.s : ℝ) ^ (2 * C₀) * (16 * (1 / 2) ^ h₀) := mul_le_mul_of_nonneg_right hb1 hpos
          _ = _ := by ring
          _ ≤ β.toReal := hsH

end FP

end AhlbergHoffman.R413
