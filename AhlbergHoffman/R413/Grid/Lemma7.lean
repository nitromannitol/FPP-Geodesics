/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R413.Grid.Cell

/-!
# The probability of the grid event

* `GP.measure_trials_fail_le`: the `T_j` trials of a cell are translates
  of `E(w_j, l_j)` in disjoint strips, so all fail with probability at most `(1 - q₀)^{T_j}`;
* `GP.measure_cell_fail_le`: a cell fails with probability at most
  `(1 - q₀)^{T_j} + 2 · 2^{-4 V_j}`;
* `GP.gridGood`: all cells of levels `J ≤ j ≤ jmax`, aligned columns `|X| ≤ (A + 4) L` and bins
  `|z| ≤ (⌈R⌉ + 1) 2^j + 1` are good; `GP.measure_gridGood_compl_le`: its failure
  probability is at most `6 C 2^{-J}` with `C` depending only on `A, R`, when
  `(1 - q₀)^{c_q} ≤ 2^{-7}`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set SimpleGraph
open scoped NNReal ENNReal

namespace AhlbergHoffman.R413

open AhlbergHoffman.Bridge AhlbergHoffman.Planar

namespace GP

variable {G : GP}

/-! ### The parallel trials -/

theorem measurableSet_trialEv (j : ℕ) (τ : ℤ × ℤ) :
    MeasurableSet[csig (regEdges (G.trialReg j τ))] (G.trialEv j τ) := by
  have e : G.trialEv j τ = {ω | ∃ z l', ω ∈ {ω' : Config | (IsLPath z l' ∧ (z 0).1 = τ.1 ∧
      (z l').1 = τ.1 + G.l j ∧ ∀ i ≤ l', z i ∈ G.trialReg j τ) ∧
      segCost ω' z 0 l' < G.m₀ * G.l j + G.Kc * G.w j}} := by
    ext ω; simp only [trialEv, mem_ofPred_eq, and_assoc]
  rw [e]
  refine measurableSet_exists_seq _ (fun z z' l' hzz => ?_) fun z l' => ?_
  · have hpath : IsLPath z l' ↔ IsLPath z' l' := by
      constructor <;> intro h k hk
      · rw [← hzz k hk.le, ← hzz (k + 1) hk]; exact h k hk
      · rw [hzz k hk.le, hzz (k + 1) hk]; exact h k hk
    have hcost : ∀ ω : Config, segCost ω z 0 l' = segCost ω z' 0 l' := by
      intro ω
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_Ico] at hk
      rw [hzz k hk.2.le, hzz (k + 1) hk.2]
    ext ω
    simp only [mem_ofPred_eq, hpath, hzz 0 (Nat.zero_le _), hzz l' le_rfl, hcost]
    constructor
    · rintro ⟨⟨h1, h2, h3, h4⟩, h5⟩
      exact ⟨⟨h1, h2, h3, fun k hk => hzz k hk ▸ h4 k hk⟩, h5⟩
    · rintro ⟨⟨h1, h2, h3, h4⟩, h5⟩
      exact ⟨⟨h1, h2, h3, fun k hk => (hzz k hk).symm ▸ h4 k hk⟩, h5⟩
  · exact FP.measurableSet_and_const fun hD =>
      measurableSet_segCost_lt_csig (segEdge_mem_regEdges hD.1 hD.2.2.2) _

/-- A translate of `E(w_j, l_j)` is a trial event. -/
theorem preimage_crossEvent_subset (j : ℕ) (τ : ℤ × ℤ) :
    (fun ω : Config => ω ∘ edgeShift τ) ⁻¹' crossEvent G.m₀ G.b G.Kc (G.w j) (G.l j) ⊆
      G.trialEv j τ := by
  rintro ω ⟨z, l', hz, h0, hl, hreg, hcost⟩
  have hz' : IsLPath (fun k => z k + τ) l' := fun k hk => (grid_adj_add_iff τ).2 (hz k hk)
  have hc := segCost_comp_edgeShift ω τ (fun k => z k + τ) (i := 0) (l := l')
    (fun k hk => by simpa using hz' k hk)
  simp only [zero_add, add_sub_cancel_right] at hc
  refine ⟨fun k => z k + τ, l', hz', ?_, ?_, fun k hk => ?_, ?_⟩
  · simp [h0]
  · simp [hl, add_comm]
  · obtain ⟨a1, a2, a3⟩ := hreg k hk
    refine ⟨?_, ?_, ?_⟩
    · simp only [Prod.fst_add, add_sub_cancel_right]; exact a1
    · simp only [Prod.fst_add, add_sub_cancel_right]; exact a2
    · rw [FP.rc_add, add_sub_cancel_right]; exact a3
  · rw [← hc]; exact hcost

theorem disjoint_trialReg {j : ℕ} (hw : 1 ≤ G.w j) {X z : ℤ} {t t' : ℕ} (htt : t ≠ t') :
    Disjoint (G.trialReg j (G.anchor j X z t)) (G.trialReg j (G.anchor j X z t')) := by
  rw [Set.disjoint_left]
  rintro y ⟨-, -, h3⟩ ⟨-, -, h3'⟩
  obtain ⟨a1, a2⟩ := rc_anchor (G := G) j X z t
  obtain ⟨b1, b2⟩ := rc_anchor (G := G) j X z t'
  have hw' : (1 : ℝ) ≤ G.w j := by exact_mod_cast hw
  have hsep : 30 * (G.w j : ℝ) ≤ |((z : ℝ) + 30 * t) * G.w j - ((z : ℝ) + 30 * t') * G.w j| := by
    have e : ((z : ℝ) + 30 * t) * G.w j - ((z : ℝ) + 30 * t') * G.w j =
        30 * ((t : ℝ) - t') * G.w j := by ring
    rw [e, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 30),
      abs_of_pos (by linarith : (0 : ℝ) < G.w j)]
    have : (1 : ℝ) ≤ |(t : ℝ) - t'| := by
      rcases lt_or_gt_of_ne htt with hl | hl
      · have : (t : ℝ) + 1 ≤ t' := by exact_mod_cast hl
        rw [abs_sub_comm, abs_of_pos (by linarith)]; linarith
      · have : (t' : ℝ) + 1 ≤ t := by exact_mod_cast hl
        rw [abs_of_pos (by linarith)]; linarith
    nlinarith
  rw [abs_le] at h3 h3'
  rw [le_abs] at hsep
  rcases hsep with hsep | hsep <;> linarith

/-- **Parallel trials.** -/
theorem measure_trials_fail_le {P : Measure Config} [IsProbabilityMeasure P] {F : Measure ℝ≥0}
    [IsProbabilityMeasure F] (hP : IsIIDWeights P F) {j : ℕ} (hw : 1 ≤ G.w j) {q₀ : ℝ≥0∞}
    (hq : q₀ ≤ P (crossEvent G.m₀ G.b G.Kc (G.w j) (G.l j))) (X z : ℤ) :
    P (⋂ t ∈ Finset.Icc 1 (G.T j), (G.trialEv j (G.anchor j X z t))ᶜ) ≤ (1 - q₀) ^ G.T j := by
  rw [measure_biInter_eq_prod hP (Finset.Icc 1 (G.T j))
    (fun t => regEdges (G.trialReg j (G.anchor j X z t)))
    (fun t _ t' _ htt => disjoint_regEdges (disjoint_trialReg hw htt)) _
    fun t _ => (measurableSet_trialEv _ _).compl]
  calc ∏ t ∈ Finset.Icc 1 (G.T j), P (G.trialEv j (G.anchor j X z t))ᶜ
      ≤ ∏ _t ∈ Finset.Icc 1 (G.T j), (1 - q₀) := by
        refine Finset.prod_le_prod fun t _ => ?_
        rw [prob_compl_eq_one_sub (csig_le _ _ (measurableSet_trialEv _ _))]
        refine tsub_le_tsub_left (hq.trans ?_) _
        rw [← measure_preimage_comp_edgeShift hP (G.anchor j X z t)]
        exact measure_mono (preimage_crossEvent_subset _ _)
    _ = (1 - q₀) ^ G.T j := by rw [Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel]

/-- **The failure probability of a cell.** -/
theorem measure_cell_fail_le {P : Measure Config} [IsProbabilityMeasure P] {F : Measure ℝ≥0}
    [IsProbabilityMeasure F] (hP : IsIIDWeights P F) {θ₀ : ℝ≥0∞} (hN : NetOK F G.M θ₀) {j : ℕ}
    (hw : 1 ≤ G.w j) {q₀ : ℝ≥0∞} (hq : q₀ ≤ P (crossEvent G.m₀ G.b G.Kc (G.w j) (G.l j)))
    (X z : ℤ) :
    P {ω | ¬ G.cellGood j X z ω} ≤
      (1 - q₀) ^ G.T j + ((2⁻¹ : ℝ≥0∞) ^ (4 * G.V j) + (2⁻¹ : ℝ≥0∞) ^ (4 * G.V j)) := by
  have hsub : {ω | ¬ G.cellGood j X z ω} ⊆
      (⋂ t ∈ Finset.Icc 1 (G.T j), (G.trialEv j (G.anchor j X z t))ᶜ) ∪
        ({ω | ¬ L2Good G.M ω (G.sqS j X z) (G.V j) (8 * G.V j + 4)} ∪
          {ω | ¬ L2Good G.M ω (G.sqE j X z) (G.V j) (8 * G.V j + 4)}) := by
    intro ω hω
    simp only [cellGood, mem_ofPred_eq, not_and_or] at hω
    rcases hω with h | h | h
    · left
      push Not at h
      simp only [mem_iInter, mem_compl_iff]
      exact fun t ht hev => h.2 t ht hev
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add
    (measure_trials_fail_le hP hw hq X z) ((measure_union_le _ _).trans (add_le_add ?_ ?_))))
  · exact measure_not_l2Good_le hN hP _ _
  · exact measure_not_l2Good_le hN hP _ _

end GP

namespace GP

variable {G : GP}

/-- The column bound at level `j`. -/
noncomputable def Cx (A : ℝ) (j : ℕ) : ℕ := (⌈A⌉₊ + 4) * 2 ^ (4 * j + 1)

/-- The bin bound at level `j`. -/
noncomputable def Cz (R : ℝ) (j : ℕ) : ℕ := (⌈R⌉₊ + 1) * 2 ^ j + 1

variable (G) in
/-- **The grid event**: all cells of levels `J ≤ j`, `4j ≤ m + 2`, are good. -/
def gridGood (J : ℕ) (A R : ℝ) (ω : Config) : Prop :=
  ∀ j, J ≤ j → 4 * j ≤ G.m + 2 → ∀ c : ℤ, |c| ≤ Cx A j → ∀ z : ℤ, |z| ≤ Cz R j →
    G.cellGood j (c * G.l j) z ω

/-- The number of cells at one level. -/
noncomputable def CAR (A R : ℝ) : ℕ := (4 * (⌈A⌉₊ + 4) + 1) * (2 * (⌈R⌉₊ + 1) + 3)

theorem card_cells_le (A R : ℝ) (j : ℕ) :
    ((Finset.Icc (-(Cx A j : ℤ)) (Cx A j)).card * (Finset.Icc (-(Cz R j : ℤ)) (Cz R j)).card : ℝ≥0∞)
      ≤ CAR A R * 32 ^ j := by
  rw [Int.card_Icc, Int.card_Icc]
  have e1 : ((Cx A j : ℤ) + 1 - -(Cx A j : ℤ)).toNat = 2 * Cx A j + 1 := by omega
  have e2 : ((Cz R j : ℤ) + 1 - -(Cz R j : ℤ)).toNat = 2 * Cz R j + 1 := by omega
  rw [e1, e2]
  have h : (2 * Cx A j + 1) * (2 * Cz R j + 1) ≤ CAR A R * 32 ^ j := by
    simp only [Cx, Cz, CAR]
    have h16 : 2 ^ (4 * j + 1) = 2 * 16 ^ j := by rw [pow_succ, pow_mul]; norm_num; ring
    have h32 : 32 ^ j = 16 ^ j * 2 ^ j := by rw [← mul_pow]; norm_num
    rw [h16, h32]
    set x := 16 ^ j
    set y := 2 ^ j
    have a1 : 1 ≤ x := Nat.one_le_pow _ _ (by norm_num)
    have a2 : 1 ≤ y := Nat.one_le_two_pow
    set a := ⌈A⌉₊ + 4
    set r := ⌈R⌉₊ + 1
    have b1 : 2 * (a * (2 * x)) + 1 ≤ (4 * a + 1) * x := by nlinarith
    have b2 : 2 * (r * y + 1) + 1 ≤ (2 * r + 3) * y := by nlinarith
    calc (2 * (a * (2 * x)) + 1) * (2 * (r * y + 1) + 1) ≤ ((4 * a + 1) * x) * ((2 * r + 3) * y) :=
          Nat.mul_le_mul b1 b2
      _ = (4 * a + 1) * (2 * r + 3) * (x * y) := by ring
  exact_mod_cast h

theorem two_inv_pow_le_of {j : ℕ} {V : ℕ} (hV : 2 * j ≤ V) :
    (2⁻¹ : ℝ≥0∞) ^ (4 * V) ≤ (2⁻¹ : ℝ≥0∞) ^ (7 * j) :=
  pow_le_pow_of_le_one zero_le (by norm_num) (by omega)

theorem pow32_mul (j : ℕ) :
    (32 : ℝ≥0∞) ^ j * (2⁻¹ : ℝ≥0∞) ^ (7 * j) = (2⁻¹ : ℝ≥0∞) ^ (2 * j) := by
  have h2 : (2 : ℝ≥0∞) * 2⁻¹ = 1 := ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  have h32 : (32 : ℝ≥0∞) * (2⁻¹) ^ 7 = (2⁻¹) ^ 2 := by
    have : (32 : ℝ≥0∞) = 2 ^ 5 := by norm_num
    rw [this, show 7 = 5 + 2 by rfl, pow_add, ← mul_assoc, ← mul_pow, h2, one_pow, one_mul]
  rw [pow_mul (2⁻¹ : ℝ≥0∞) 7 j, ← mul_pow, h32, ← pow_mul]

theorem sum_Icc_two_inv_le (J N : ℕ) :
    ∑ j ∈ Finset.Icc J N, (2⁻¹ : ℝ≥0∞) ^ j ≤ 2 * (2⁻¹ : ℝ≥0∞) ^ J := by
  rcases lt_or_ge N J with h | h
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; exact zero_le
  have e : Finset.Icc J N = Finset.Ico J (N + 1) := rfl
  rw [e, Finset.sum_Ico_eq_sum_range]
  simp_rw [pow_add]
  rw [← Finset.mul_sum, mul_comm]
  gcongr
  calc ∑ k ∈ Finset.range (N + 1 - J), (2⁻¹ : ℝ≥0∞) ^ k ≤ ∑' k, (2⁻¹ : ℝ≥0∞) ^ k :=
        ENNReal.sum_le_tsum _
    _ = 2 := ENNReal.tsum_geometric_two

/-- **The grid event fails with probability at most `6 C_{A,R} 2^{-J}`.** -/
theorem measure_gridGood_compl_le {P : Measure Config} [IsProbabilityMeasure P]
    {F : Measure ℝ≥0} [IsProbabilityMeasure F] (hP : IsIIDWeights P F) {θ₀ : ℝ≥0∞}
    (hN : NetOK F G.M θ₀) {J : ℕ} {A R : ℝ} {q₀ : ℝ≥0∞}
    (hcq : (1 - q₀) ^ G.cq ≤ (2⁻¹ : ℝ≥0∞) ^ 7)
    (hw : ∀ j, J ≤ j → 4 * j ≤ G.m + 2 → 1 ≤ G.w j)
    (hV : ∀ j, J ≤ j → 4 * j ≤ G.m + 2 → 2 * j ≤ G.V j)
    (hq : ∀ j, J ≤ j → 4 * j ≤ G.m + 2 → q₀ ≤ P (crossEvent G.m₀ G.b G.Kc (G.w j) (G.l j))) :
    P {ω | ¬ G.gridGood J A R ω} ≤ 6 * CAR A R * (2⁻¹ : ℝ≥0∞) ^ J := by
  set jm := (G.m + 2) / 4
  have hsub : {ω | ¬ G.gridGood J A R ω} ⊆ ⋃ j ∈ Finset.Icc J jm,
      ⋃ c ∈ Finset.Icc (-(Cx A j : ℤ)) (Cx A j), ⋃ z ∈ Finset.Icc (-(Cz R j : ℤ)) (Cz R j),
        {ω | ¬ G.cellGood j (c * G.l j) z ω} := by
    intro ω hω
    simp only [gridGood, mem_ofPred_eq, not_forall] at hω
    obtain ⟨j, hJ, hj, c, hc, z, hz, hbad⟩ := hω
    rw [abs_le] at hc hz
    exact mem_iUnion₂.2 ⟨j, Finset.mem_Icc.2 ⟨hJ, (Nat.le_div_iff_mul_le (by norm_num)).2
      (by omega)⟩, mem_iUnion₂.2 ⟨c, Finset.mem_Icc.2 hc, mem_iUnion₂.2 ⟨z,
        Finset.mem_Icc.2 hz, hbad⟩⟩⟩
  have hcell : ∀ j ∈ Finset.Icc J jm, ∀ c z, P {ω | ¬ G.cellGood j (c * G.l j) z ω} ≤
      3 * (2⁻¹ : ℝ≥0∞) ^ (7 * j) := by
    intro j hj c z
    rw [Finset.mem_Icc] at hj
    have hj4 : 4 * j ≤ G.m + 2 := by
      have := (Nat.le_div_iff_mul_le (by norm_num)).1 hj.2; omega
    refine (measure_cell_fail_le hP hN (hw j hj.1 hj4) (hq j hj.1 hj4) _ z).trans ?_
    have h1 : (1 - q₀) ^ G.T j ≤ (2⁻¹ : ℝ≥0∞) ^ (7 * j) := by
      rw [T, pow_mul, pow_mul]
      exact pow_le_pow_left₀ zero_le hcq j
    have h2 := two_inv_pow_le_of (hV j hj.1 hj4)
    calc (1 - q₀) ^ G.T j + ((2⁻¹ : ℝ≥0∞) ^ (4 * G.V j) + (2⁻¹ : ℝ≥0∞) ^ (4 * G.V j))
        ≤ (2⁻¹ : ℝ≥0∞) ^ (7 * j) + ((2⁻¹ : ℝ≥0∞) ^ (7 * j) + (2⁻¹ : ℝ≥0∞) ^ (7 * j)) := by
          gcongr
      _ = 3 * (2⁻¹ : ℝ≥0∞) ^ (7 * j) := by ring
  calc P {ω | ¬ G.gridGood J A R ω}
      ≤ ∑ j ∈ Finset.Icc J jm, ∑ c ∈ Finset.Icc (-(Cx A j : ℤ)) (Cx A j),
          ∑ z ∈ Finset.Icc (-(Cz R j : ℤ)) (Cz R j), P {ω | ¬ G.cellGood j (c * G.l j) z ω} := by
        refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
        refine Finset.sum_le_sum fun j _ => (measure_biUnion_finset_le _ _).trans ?_
        exact Finset.sum_le_sum fun c _ => measure_biUnion_finset_le _ _
    _ ≤ ∑ j ∈ Finset.Icc J jm, ∑ _c ∈ Finset.Icc (-(Cx A j : ℤ)) (Cx A j),
          ∑ _z ∈ Finset.Icc (-(Cz R j : ℤ)) (Cz R j), 3 * (2⁻¹ : ℝ≥0∞) ^ (7 * j) :=
        Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun c _ =>
          Finset.sum_le_sum fun z _ => hcell j hj c z
    _ = ∑ j ∈ Finset.Icc J jm, ((Finset.Icc (-(Cx A j : ℤ)) (Cx A j)).card *
          (Finset.Icc (-(Cz R j : ℤ)) (Cz R j)).card : ℝ≥0∞) * (3 * (2⁻¹ : ℝ≥0∞) ^ (7 * j)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]; ring
    _ ≤ ∑ j ∈ Finset.Icc J jm, (CAR A R * 32 ^ j : ℝ≥0∞) * (3 * (2⁻¹ : ℝ≥0∞) ^ (7 * j)) :=
        Finset.sum_le_sum fun j _ => mul_le_mul_left (card_cells_le A R j) _
    _ = ∑ j ∈ Finset.Icc J jm, 3 * CAR A R * (2⁻¹ : ℝ≥0∞) ^ (2 * j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← pow32_mul]; ring
    _ ≤ ∑ j ∈ Finset.Icc J jm, 3 * CAR A R * (2⁻¹ : ℝ≥0∞) ^ j :=
        Finset.sum_le_sum fun j _ => mul_le_mul_right
          (pow_le_pow_of_le_one zero_le (by norm_num : (2⁻¹ : ℝ≥0∞) ≤ 1) (by omega : j ≤ 2 * j)) _
    _ = 3 * CAR A R * ∑ j ∈ Finset.Icc J jm, (2⁻¹ : ℝ≥0∞) ^ j := by rw [Finset.mul_sum]
    _ ≤ 3 * CAR A R * (2 * (2⁻¹ : ℝ≥0∞) ^ J) := by gcongr; exact sum_Icc_two_inv_le J jm
    _ = 6 * CAR A R * (2⁻¹ : ℝ≥0∞) ^ J := by ring

end GP

end AhlbergHoffman.R413
