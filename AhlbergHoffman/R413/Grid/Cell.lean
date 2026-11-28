/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R413.Fast.Lemma5

/-!
# Grid cells

At level `j` one uses the meshes `l_j = 2^{m - 4j - 1}` and `w_j = 2^{k - j}`. A *cell* is
an aligned column `X` (a multiple of `l_j`) and a transverse bin `[z w_j, (z + 1) w_j]`. Its
`T_j = c_q j` parallel trials are translates of `E(w_j, l_j)` anchored at
`(X, ⌊bX⌋ + (z + 30 t) w_j)`, `1 ≤ t ≤ T_j` (`j²` trials would also do; `c_q j` suffice), and two
squares of side `V_j = (30 T_j + 12) w_j` at the two end columns carry the trimming-and-attaching lemma.

* `GP`: the parameters; `GP.cellGood`: the cell event;
* `GP.cell_connect` (deterministic): on a good cell with small holes, any two
  usable vertices on the end columns near a target `r₀` in the bin are joined at cost
  `m₀ l_j + ex_j`, `ex_j = K w_j + 2 M (66 V_j + 32)`, within `10 V_j` longitudinally and `22 V_j`
  transversally (including the small-span case).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set SimpleGraph
open scoped NNReal ENNReal

namespace AhlbergHoffman.R413

open AhlbergHoffman.Bridge AhlbergHoffman.Planar

/-- The parameters of the multiscale grid. -/
structure GP where
  b : ℝ
  m₀ : ℝ
  Kc : ℝ
  k : ℕ
  m : ℕ
  cq : ℕ
  h₀ : ℕ
  M : ℝ≥0

namespace GP

variable (G : GP)

/-- The transverse mesh `w_j = 2^{k - j}`. -/
def w (j : ℕ) : ℕ := 2 ^ (G.k - j)

/-- The longitudinal mesh `l_j = 2^{max(0, m - 4j - 1)}`. -/
def l (j : ℕ) : ℕ := 2 ^ (G.m - 4 * j - 1)

/-- The number of parallel trials at level `j`. -/
def T (j : ℕ) : ℕ := G.cq * j

/-- The side of the attachment squares at level `j`. -/
def V (j : ℕ) : ℕ := (30 * G.T j + 12) * G.w j

/-- The anchor of the `t`-th trial of the cell `(j, X, z)`. -/
noncomputable def anchor (j : ℕ) (X z : ℤ) (t : ℕ) : ℤ × ℤ :=
  (X, ⌊G.b * X⌋ + (z + 30 * t) * G.w j)

/-- The region of a translate of `D(w_j, l_j)` anchored at `τ`. -/
def trialReg (j : ℕ) (τ : ℤ × ℤ) : Set (ℤ × ℤ) :=
  {y | -(G.l j : ℤ) ≤ y.1 - τ.1 ∧ y.1 - τ.1 ≤ 2 * G.l j ∧ |rc G.b y - rc G.b τ| ≤ 8 * G.w j}

/-- The translate of `E(w_j, l_j)` anchored at `τ`. -/
def trialEv (j : ℕ) (τ : ℤ × ℤ) : Set Config :=
  {ω | ∃ (z : ℕ → ℤ × ℤ) (l' : ℕ), IsLPath z l' ∧ (z 0).1 = τ.1 ∧ (z l').1 = τ.1 + G.l j ∧
    (∀ i ≤ l', z i ∈ G.trialReg j τ) ∧ segCost ω z 0 l' < G.m₀ * G.l j + G.Kc * G.w j}

/-- The attachment square at the start column of a cell. -/
noncomputable def sqS (j : ℕ) (X z : ℤ) : ℤ × ℤ :=
  (X - G.w j, ⌊G.b * X⌋ + z * G.w j - G.w j)

/-- The attachment square at the end column of a cell. -/
noncomputable def sqE (j : ℕ) (X z : ℤ) : ℤ × ℤ :=
  (X + G.l j - G.w j, ⌊G.b * (X + G.l j : ℤ)⌋ + z * G.w j - G.w j)

/-- **The cell event**: a successful trial (if the span exceeds `4h + 2`) and Lemma 2 on both
attachment squares. -/
def cellGood (j : ℕ) (X z : ℤ) (ω : Config) : Prop :=
  (4 * G.h₀ + 2 < G.l j → ∃ t ∈ Finset.Icc 1 (G.T j), ω ∈ G.trialEv j (G.anchor j X z t)) ∧
    L2Good G.M ω (G.sqS j X z) (G.V j) (8 * G.V j + 4) ∧
      L2Good G.M ω (G.sqE j X z) (G.V j) (8 * G.V j + 4)

/-- The cost excess of one cell. -/
noncomputable def ex (j : ℕ) : ℝ := G.Kc * G.w j + 2 * (G.M * (66 * (G.V j : ℝ) + 32))

/-- The region of a cell, where small holes are required. -/
def cellReg (j : ℕ) (X z : ℤ) : Set (ℤ × ℤ) :=
  {y | (X : ℝ) - G.l j - 10 * G.V j ≤ y.1 ∧ (y.1 : ℝ) ≤ X + 2 * G.l j + 10 * G.V j ∧
    |rc G.b y - z * G.w j| ≤ 23 * G.V j}

variable {G}

theorem rc_anchor (j : ℕ) (X z : ℤ) (t : ℕ) :
    ((z + 30 * t) * G.w j : ℝ) - 1 < rc G.b (G.anchor j X z t) ∧
      rc G.b (G.anchor j X z t) ≤ (z + 30 * t) * G.w j := by
  simp only [anchor, rc]
  have h1 := Int.floor_le (G.b * X)
  have h2 := Int.lt_floor_add_one (G.b * X)
  push_cast
  constructor <;> linarith

theorem L2Good.walk {ω : Config} {a : ℤ × ℤ} {v : ℕ} (hL : L2Good G.M ω a v (8 * v + 4))
    {p q : ℤ × ℤ} (hp : p ∈ sqBox a v) (hq : q ∈ sqBox a v)
    (hpC : p ∈ usableSet (badSet G.M ω)) (hqC : q ∈ usableSet (badSet G.M ω)) :
    ∃ w : grid.Walk p q, (walkCost ω w : ℝ) ≤ G.M * (66 * (v : ℝ) + 32) ∧
      ∀ x ∈ w.support, a.1 - (8 * v + 5) ≤ x.1 ∧ x.1 ≤ a.1 + 9 * v + 5 ∧
        a.2 - (8 * v + 5) ≤ x.2 ∧ x.2 ≤ a.2 + 9 * v + 5 := by
  obtain ⟨w, hw1, hw2⟩ := lemma2_det hL hp hq hpC hqC
  refine ⟨w, hw1.trans (le_of_eq (by push_cast; ring)), fun x hx => ?_⟩
  obtain ⟨a1, a2, a3, a4⟩ := hw2 x hx
  push_cast at a1 a2 a3 a4
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Coordinates of a point in an attachment square relative to the bin. -/
theorem rc_of_sq {j : ℕ} {a : ℤ × ℤ} {ξ z : ℤ} (hb : |G.b| ≤ 1)
    (ha : a = (ξ - G.w j, ⌊G.b * ξ⌋ + z * G.w j - G.w j)) {x : ℤ × ℤ}
    (h1 : a.1 - (8 * G.V j + 5 : ℤ) ≤ x.1) (h2 : x.1 ≤ a.1 + 9 * G.V j + 5)
    (h3 : a.2 - (8 * G.V j + 5 : ℤ) ≤ x.2) (h4 : x.2 ≤ a.2 + 9 * G.V j + 5) (hwV : G.w j ≤ G.V j)
    (hV1 : 5 ≤ G.V j) :
    |rc G.b x - z * G.w j| ≤ 22 * G.V j ∧ (ξ : ℝ) - 10 * G.V j ≤ x.1 ∧
      (x.1 : ℝ) ≤ ξ + 10 * G.V j := by
  subst ha
  simp only at h1 h2 h3 h4
  have hf1 := Int.floor_le (G.b * ξ)
  have hf2 := Int.lt_floor_add_one (G.b * ξ)
  have r1 : ((x.1 : ℤ) : ℝ) ≤ ξ - G.w j + 9 * G.V j + 5 := by exact_mod_cast h2
  have r2 : (ξ : ℝ) - G.w j - (8 * G.V j + 5) ≤ x.1 := by exact_mod_cast h1
  have r3 : (x.2 : ℝ) ≤ ⌊G.b * ξ⌋ + z * G.w j - G.w j + 9 * G.V j + 5 := by exact_mod_cast h4
  have r4 : (⌊G.b * ξ⌋ : ℝ) + z * G.w j - G.w j - (8 * G.V j + 5) ≤ x.2 := by exact_mod_cast h3
  have hV : (5 : ℝ) ≤ G.V j := by exact_mod_cast hV1
  have hw : (G.w j : ℝ) ≤ G.V j := by exact_mod_cast hwV
  have hw0 : (0 : ℝ) ≤ G.w j := by positivity
  have hdx : |(x.1 : ℝ) - ξ| ≤ 10 * G.V j := by rw [abs_le]; constructor <;> linarith
  have hbx : |G.b * ((x.1 : ℝ) - ξ)| ≤ 10 * G.V j := by
    rw [abs_mul]
    calc |G.b| * |(x.1 : ℝ) - ξ| ≤ 1 * (10 * G.V j) := by gcongr
      _ = _ := one_mul _
  rw [abs_le] at hbx
  refine ⟨?_, by linarith, by linarith⟩
  simp only [rc]
  rw [abs_le]
  constructor <;> nlinarith

theorem mem_sqBox_of_real {ξ z : ℤ} {w V : ℕ} {b : ℝ} {x : ℤ × ℤ}
    (h1 : (ξ : ℝ) - w ≤ x.1) (h2 : (x.1 : ℝ) ≤ ξ - w + V)
    (h3 : b * ξ + z * w - w ≤ x.2) (h4 : (x.2 : ℝ) ≤ b * ξ - 1 + z * w - w + V) :
    x ∈ sqBox (ξ - w, ⌊b * ξ⌋ + z * w - w) V := by
  have hf1 := Int.floor_le (b * ξ)
  have hf2 := Int.lt_floor_add_one (b * ξ)
  rw [mem_sqBox_iff]
  simp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · have : ((ξ - w : ℤ) : ℝ) ≤ x.1 := by push_cast; linarith
    exact_mod_cast this
  · have : (x.1 : ℝ) ≤ ((ξ - w + V : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  · have : ((⌊b * ξ⌋ + z * w - w : ℤ) : ℝ) ≤ x.2 := by push_cast; linarith
    exact_mod_cast this
  · have : (x.2 : ℝ) ≤ ((⌊b * ξ⌋ + z * w - w + V : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this

/-- The relation `y = r + b x`. -/
theorem snd_eq_rc (b : ℝ) (x : ℤ × ℤ) : (x.2 : ℝ) = rc b x + b * x.1 := by simp only [rc]; ring

/-- Numerical facts about a level. -/
theorem level_facts {j : ℕ} (hT : 1 ≤ G.T j) (hw : 6 * G.h₀ + 4 ≤ G.w j) :
    (G.V j : ℝ) = 30 * ((G.T j : ℝ) * G.w j) + 12 * G.w j ∧ (G.w j : ℝ) ≤ (G.T j : ℝ) * G.w j ∧
      G.w j ≤ G.V j ∧ 5 ≤ G.V j := by
  have hwR : (6 * G.h₀ + 4 : ℝ) ≤ G.w j := by exact_mod_cast hw
  have hTR : (1 : ℝ) ≤ G.T j := by exact_mod_cast hT
  have hh0 : (0 : ℝ) ≤ G.h₀ := by positivity
  have hVdef : (G.V j : ℝ) = 30 * ((G.T j : ℝ) * G.w j) + 12 * G.w j := by
    simp only [V]; push_cast; ring
  have hTw : (G.w j : ℝ) ≤ (G.T j : ℝ) * G.w j := by nlinarith
  refine ⟨hVdef, hTw, ?_, ?_⟩
  · have : (G.w j : ℝ) ≤ G.V j := by linarith
    exact_mod_cast this
  · have : (5 : ℝ) ≤ G.V j := by linarith
    exact_mod_cast this

theorem abs_b_mul_le (hb : |G.b| ≤ 1) {x : ℝ} {c : ℝ} (h : |x| ≤ c) : |G.b * x| ≤ c := by
  rw [abs_mul]
  calc |G.b| * |x| ≤ 1 * c := by gcongr
    _ = c := one_mul c

/-- A trimmed trial start lies in the start square. -/
theorem mem_sqS_trial (hb : |G.b| ≤ 1) {j : ℕ} (hT : 1 ≤ G.T j) (hw : 6 * G.h₀ + 4 ≤ G.w j)
    {X z : ℤ} {t : ℕ} (ht1 : 1 ≤ t) (ht2 : t ≤ G.T j) {y y0 : ℤ × ℤ} (h0 : (y0.1 : ℝ) = X)
    (hd1 : |(y.1 : ℝ) - y0.1| ≤ 2 * G.h₀ + 1) (hd2 : |(y.2 : ℝ) - y0.2| ≤ 2 * G.h₀ + 1)
    (hr : |rc G.b y0 - rc G.b (G.anchor j X z t)| ≤ 8 * G.w j) :
    y ∈ sqBox (G.sqS j X z) (G.V j) := by
  obtain ⟨hVdef, hTw, -, -⟩ := level_facts hT hw
  have hwR : (6 * G.h₀ + 4 : ℝ) ≤ G.w j := by exact_mod_cast hw
  have htR1 : (1 : ℝ) ≤ t := by exact_mod_cast ht1
  have htR2 : (t : ℝ) ≤ G.T j := by exact_mod_cast ht2
  have hw0 : (0 : ℝ) ≤ G.w j := by positivity
  have htw1 : (G.w j : ℝ) ≤ t * G.w j := by nlinarith
  have htw2 : (t : ℝ) * G.w j ≤ G.T j * G.w j := by nlinarith
  obtain ⟨ra1, ra2⟩ := rc_anchor (G := G) j X z t
  have hbd := abs_b_mul_le hb hd1
  rw [abs_le] at hd1 hd2 hr hbd
  have s0 := snd_eq_rc G.b y0
  have s1 := snd_eq_rc G.b y
  rw [h0] at s0
  refine mem_sqBox_of_real ?_ ?_ ?_ ?_ <;> nlinarith

/-- A trimmed trial end lies in the end square. -/
theorem mem_sqE_trial (hb : |G.b| ≤ 1) {j : ℕ} (hT : 1 ≤ G.T j) (hw : 6 * G.h₀ + 4 ≤ G.w j)
    {X z : ℤ} {t : ℕ} (ht1 : 1 ≤ t) (ht2 : t ≤ G.T j) {y y0 : ℤ × ℤ}
    (h0 : (y0.1 : ℝ) = X + G.l j)
    (hd1 : |(y.1 : ℝ) - y0.1| ≤ 2 * G.h₀ + 1) (hd2 : |(y.2 : ℝ) - y0.2| ≤ 2 * G.h₀ + 1)
    (hr : |rc G.b y0 - rc G.b (G.anchor j X z t)| ≤ 8 * G.w j) :
    y ∈ sqBox (G.sqE j X z) (G.V j) := by
  obtain ⟨hVdef, hTw, -, -⟩ := level_facts hT hw
  have hwR : (6 * G.h₀ + 4 : ℝ) ≤ G.w j := by exact_mod_cast hw
  have htR1 : (1 : ℝ) ≤ t := by exact_mod_cast ht1
  have htR2 : (t : ℝ) ≤ G.T j := by exact_mod_cast ht2
  have hw0 : (0 : ℝ) ≤ G.w j := by positivity
  have htw1 : (G.w j : ℝ) ≤ t * G.w j := by nlinarith
  have htw2 : (t : ℝ) * G.w j ≤ G.T j * G.w j := by nlinarith
  have hrc : rc G.b (G.anchor j X z t) = ⌊G.b * X⌋ + (z + 30 * t) * G.w j - G.b * X := by
    simp only [anchor, rc]; push_cast; ring
  have hfX1 := Int.floor_le (G.b * (X : ℝ))
  have hfX2 := Int.lt_floor_add_one (G.b * (X : ℝ))
  have hbd := abs_b_mul_le hb hd1
  rw [abs_le] at hd1 hd2 hr hbd
  rw [hrc] at hr
  have s0 := snd_eq_rc G.b y0
  have s1 := snd_eq_rc G.b y
  rw [h0] at s0
  have hl0 : (0 : ℝ) ≤ G.l j := by positivity
  refine mem_sqBox_of_real (ξ := X + G.l j) ?_ ?_ ?_ ?_ <;> push_cast <;> nlinarith

/-- **The trimmed trial of a good cell**: on small holes, a successful trial yields usable
endpoints in the two squares, joined at cost below `m₀ l_j + K w_j` inside the trial region. -/
theorem trim_trial (hb : |G.b| ≤ 1) {j : ℕ} (hT : 1 ≤ G.T j) (hw : 6 * G.h₀ + 4 ≤ G.w j)
    {X z : ℤ} {ω : Config} {t : ℕ} (ht : t ∈ Finset.Icc 1 (G.T j))
    (hev : ω ∈ G.trialEv j (G.anchor j X z t)) (hspan : 4 * G.h₀ + 2 < G.l j)
    (hsm : ∀ y ∈ G.trialReg j (G.anchor j X z t), SmallAt (badSet G.M ω) G.h₀ y) :
    ∃ (y₁ y₂ : ℤ × ℤ) (σ : grid.Walk y₁ y₂), y₁ ∈ usableSet (badSet G.M ω) ∧
      y₂ ∈ usableSet (badSet G.M ω) ∧ y₁ ∈ sqBox (G.sqS j X z) (G.V j) ∧
        y₂ ∈ sqBox (G.sqE j X z) (G.V j) ∧
          (walkCost ω σ : ℝ) < G.m₀ * G.l j + G.Kc * G.w j ∧
            ∀ x ∈ σ.support, x ∈ G.trialReg j (G.anchor j X z t) := by
  rw [Finset.mem_Icc] at ht
  obtain ⟨Γ, l', hΓ, hΓ0, hΓl, hΓreg, hΓc⟩ := hev
  have hC : ∃ i ≤ l', Γ i ∈ usableSet (badSet G.M ω) := by
    by_contra hne
    push Not at hne
    have := (near_of_forall_notMem hΓ (hsm _ (hΓreg 0 (Nat.zero_le _))) hne l' le_rfl).1
    rw [hΓl, hΓ0] at this
    simp only [add_sub_cancel_left] at this
    rw [abs_of_nonneg (by positivity)] at this
    omega
  obtain ⟨i, i', hii, hil, hiC, hi'C, hi1, hi2, hi'1, hi'2⟩ := exists_trim hΓ
    (hsm _ (hΓreg 0 (Nat.zero_le _))) (hsm _ (hΓreg l' le_rfl)) hC
  have e1 : |((Γ i).1 : ℝ) - (Γ 0).1| ≤ 2 * G.h₀ + 1 := by exact_mod_cast hi1
  have e2 : |((Γ i).2 : ℝ) - (Γ 0).2| ≤ 2 * G.h₀ + 1 := by exact_mod_cast hi2
  have e3 : |((Γ i').1 : ℝ) - (Γ l').1| ≤ 2 * G.h₀ + 1 := by exact_mod_cast hi'1
  have e4 : |((Γ i').2 : ℝ) - (Γ l').2| ≤ 2 * G.h₀ + 1 := by exact_mod_cast hi'2
  have g0 : ((Γ 0).1 : ℝ) = X := by
    have : (Γ 0).1 = X := by rw [hΓ0]; rfl
    exact_mod_cast this
  have gl : ((Γ l').1 : ℝ) = X + G.l j := by
    have : (Γ l').1 = X + G.l j := by rw [hΓl]; rfl
    exact_mod_cast this
  refine ⟨Γ i, Γ i', subWalk Γ hΓ i i' hii hil, hiC, hi'C,
    mem_sqS_trial hb hT hw ht.1 ht.2 g0 e1 e2 (hΓreg 0 (Nat.zero_le _)).2.2,
    mem_sqE_trial hb hT hw ht.1 ht.2 gl e3 e4 (hΓreg l' le_rfl).2.2, ?_, fun x hx => ?_⟩
  · rw [walkCost_subWalk]
    exact lt_of_le_of_lt (segCost_mono (Nat.zero_le i) hil) hΓc
  · obtain ⟨i₀, -, hi₀, rfl⟩ := mem_support_subWalk hx
    exact hΓreg i₀ (by omega)

theorem trialReg_subset_cellReg {j : ℕ} (hT : 1 ≤ G.T j) (hw : 6 * G.h₀ + 4 ≤ G.w j)
    {X z : ℤ} {t : ℕ} (ht : t ∈ Finset.Icc 1 (G.T j)) {r₀ : ℝ}
    (hr₀ : (z : ℝ) * G.w j ≤ r₀ ∧ r₀ ≤ (z + 1) * G.w j) {x : ℤ × ℤ}
    (hx : x ∈ G.trialReg j (G.anchor j X z t)) :
    (X : ℝ) - G.l j - 10 * G.V j ≤ x.1 ∧ (x.1 : ℝ) ≤ X + 2 * G.l j + 10 * G.V j ∧
      |rc G.b x - r₀| ≤ 23 * G.V j ∧ |rc G.b x - z * G.w j| ≤ 23 * G.V j := by
  rw [Finset.mem_Icc] at ht
  obtain ⟨hVdef, hTw, -, -⟩ := level_facts hT hw
  have htR1 : (1 : ℝ) ≤ t := by exact_mod_cast ht.1
  have htR2 : (t : ℝ) ≤ G.T j := by exact_mod_cast ht.2
  have hw0 : (0 : ℝ) ≤ G.w j := by positivity
  have htw2 : (t : ℝ) * G.w j ≤ G.T j * G.w j := by nlinarith
  have htw0 : (0 : ℝ) ≤ t * G.w j := by positivity
  obtain ⟨ra1, ra2⟩ := rc_anchor (G := G) j X z t
  obtain ⟨b1, b2, b3⟩ := hx
  simp only [anchor] at b1 b2
  have b1' : (-(G.l j : ℝ)) ≤ (x.1 : ℝ) - X := by exact_mod_cast b1
  have b2' : (x.1 : ℝ) - X ≤ 2 * G.l j := by exact_mod_cast b2
  have hl0 : (0 : ℝ) ≤ G.l j := by positivity
  have hV0 : (0 : ℝ) ≤ G.V j := by positivity
  have hw1 : (4 : ℝ) ≤ G.w j := by
    have : (6 * G.h₀ + 4 : ℝ) ≤ G.w j := by exact_mod_cast hw
    have : (0 : ℝ) ≤ G.h₀ := by positivity
    linarith
  rw [abs_le] at b3
  obtain ⟨hr1, hr2⟩ := hr₀
  refine ⟨by linarith, by linarith, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> nlinarith

/-- **Connection in one cell** (deterministic, including the small-span case). -/
theorem cell_connect (hb : |G.b| ≤ 1) (hK : 0 ≤ G.Kc) (hm : 0 ≤ G.m₀) {j : ℕ}
    (hT : 1 ≤ G.T j) (hw : 6 * G.h₀ + 4 ≤ G.w j) {X z : ℤ} {ω : Config}
    (hcell : G.cellGood j X z ω)
    (hsm : ∀ y ∈ G.cellReg j X z, SmallAt (badSet G.M ω) G.h₀ y)
    {r₀ : ℝ} (hr₀ : (z : ℝ) * G.w j ≤ r₀ ∧ r₀ ≤ (z + 1) * G.w j) {p q : ℤ × ℤ}
    (hp1 : p.1 = X) (hq1 : q.1 = X + G.l j) (hpr : |rc G.b p - r₀| ≤ 2 * G.h₀ + 1)
    (hqr : |rc G.b q - r₀| ≤ 2 * G.h₀ + 1)
    (hpC : p ∈ usableSet (badSet G.M ω)) (hqC : q ∈ usableSet (badSet G.M ω)) :
    ∃ w : grid.Walk p q, (walkCost ω w : ℝ) ≤ G.m₀ * G.l j + G.ex j ∧
      ∀ x ∈ w.support, (X : ℝ) - G.l j - 10 * G.V j ≤ x.1 ∧
        (x.1 : ℝ) ≤ X + 2 * G.l j + 10 * G.V j ∧ |rc G.b x - r₀| ≤ 23 * G.V j := by
  obtain ⟨htrial, hL2s, hL2e⟩ := hcell
  obtain ⟨hVdef, hTw, hwV, hV5⟩ := level_facts hT hw
  have hwR : (6 * G.h₀ + 4 : ℝ) ≤ G.w j := by exact_mod_cast hw
  have hw0 : (0 : ℝ) ≤ G.w j := by positivity
  have hh0 : (0 : ℝ) ≤ G.h₀ := by positivity
  have hl0 : (0 : ℝ) ≤ G.l j := by positivity
  have hMex : 0 ≤ (G.M : ℝ) * (66 * (G.V j : ℝ) + 32) := by positivity
  have hex : G.ex j = G.Kc * G.w j + 2 * (G.M * (66 * (G.V j : ℝ) + 32)) := rfl
  have hKw : 0 ≤ G.Kc * G.w j := mul_nonneg hK hw0
  have hbl := abs_b_mul_le hb (show |(G.l j : ℝ)| ≤ G.l j by rw [abs_of_nonneg hl0])
  rw [abs_le] at hpr hqr hbl
  obtain ⟨hr₀1, hr₀2⟩ := hr₀
  have hp1R : (p.1 : ℝ) = X := by exact_mod_cast hp1
  have hq1R : (q.1 : ℝ) = X + G.l j := by exact_mod_cast hq1
  have sp := snd_eq_rc G.b p
  have sq := snd_eq_rc G.b q
  rw [hp1R] at sp
  rw [hq1R] at sq
  have hpS : p ∈ sqBox (G.sqS j X z) (G.V j) := by
    refine mem_sqBox_of_real ?_ ?_ ?_ ?_ <;> linarith
  -- confinement of attachment walks
  have hconfS : ∀ x : ℤ × ℤ, (G.sqS j X z).1 - (8 * G.V j + 5 : ℤ) ≤ x.1 →
      x.1 ≤ (G.sqS j X z).1 + 9 * G.V j + 5 → (G.sqS j X z).2 - (8 * G.V j + 5 : ℤ) ≤ x.2 →
      x.2 ≤ (G.sqS j X z).2 + 9 * G.V j + 5 →
      (X : ℝ) - G.l j - 10 * G.V j ≤ x.1 ∧ (x.1 : ℝ) ≤ X + 2 * G.l j + 10 * G.V j ∧
        |rc G.b x - r₀| ≤ 23 * G.V j := by
    intro x a1 a2 a3 a4
    obtain ⟨c1, c2, c3⟩ := rc_of_sq hb rfl a1 a2 a3 a4 hwV hV5
    rw [abs_le] at c1 ⊢
    refine ⟨by linarith, by linarith, by constructor <;> linarith⟩
  by_cases hspan : 4 * G.h₀ + 2 < G.l j
  · -- a successful trial, trimmed and attached
    obtain ⟨t, ht, hev⟩ := htrial hspan
    have hsmt : ∀ y ∈ G.trialReg j (G.anchor j X z t), SmallAt (badSet G.M ω) G.h₀ y := by
      intro y hy
      obtain ⟨a1, a2, -, a4⟩ := trialReg_subset_cellReg hT hw ht ⟨hr₀1, hr₀2⟩ hy
      exact hsm y ⟨a1, a2, a4⟩
    obtain ⟨y₁, y₂, σ, hy₁C, hy₂C, hy₁S, hy₂E, hσc, hσs⟩ := trim_trial hb hT hw ht hev hspan hsmt
    have hqE : q ∈ sqBox (G.sqE j X z) (G.V j) := by
      refine mem_sqBox_of_real (ξ := X + G.l j) ?_ ?_ ?_ ?_ <;> push_cast <;> linarith
    obtain ⟨w₁, hw₁c, hw₁s⟩ := L2Good.walk hL2s hpS hy₁S hpC hy₁C
    obtain ⟨w₂, hw₂c, hw₂s⟩ := L2Good.walk hL2e hy₂E hqE hy₂C hqC
    refine ⟨(w₁.append σ).append w₂, ?_, fun x hx => ?_⟩
    · rw [AhlbergHoffman.Glue.walkCost_append, AhlbergHoffman.Glue.walkCost_append,
        NNReal.coe_add, NNReal.coe_add, hex]
      linarith
    · rw [Walk.mem_support_append_iff, Walk.mem_support_append_iff] at hx
      rcases hx with (hx | hx) | hx
      · obtain ⟨a1, a2, a3, a4⟩ := hw₁s x hx
        exact hconfS x a1 a2 a3 a4
      · obtain ⟨a1, a2, a3, -⟩ := trialReg_subset_cellReg hT hw ht ⟨hr₀1, hr₀2⟩ (hσs x hx)
        exact ⟨a1, a2, a3⟩
      · obtain ⟨a1, a2, a3, a4⟩ := hw₂s x hx
        obtain ⟨c1, c2, c3⟩ := rc_of_sq (ξ := X + G.l j) hb rfl a1 a2 a3 a4 hwV hV5
        push_cast at c2 c3
        rw [abs_le] at c1 ⊢
        refine ⟨by linarith, by linarith, by constructor <;> linarith⟩
  · -- the small-span case
    push Not at hspan
    have hlR : (G.l j : ℝ) ≤ 4 * G.h₀ + 2 := by exact_mod_cast hspan
    have hqS : q ∈ sqBox (G.sqS j X z) (G.V j) := by
      refine mem_sqBox_of_real ?_ ?_ ?_ ?_ <;> linarith
    obtain ⟨w₁, hw₁c, hw₁s⟩ := L2Good.walk hL2s hpS hqS hpC hqC
    refine ⟨w₁, ?_, fun x hx => ?_⟩
    · have : 0 ≤ G.m₀ * G.l j := mul_nonneg hm hl0
      rw [hex]; linarith
    · obtain ⟨a1, a2, a3, a4⟩ := hw₁s x hx
      exact hconfS x a1 a2 a3 a4

end GP

end AhlbergHoffman.R413
