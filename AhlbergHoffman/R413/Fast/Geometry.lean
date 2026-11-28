/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R413.Local.Percolation
public import AhlbergHoffman.R413.Travel.Lemma4

/-!
# The site geometry of the proof of the fast-crossing lemma

At each percolation site `v = (v₁, v₂)` one places a block of `N` parallel crossing trials.
With `i = v₁ + v₂` and `j = v₁ + 2 v₂ = i + v₂`, the block starts at column `X_v = i (n + d)` and
is centred transversally at `c_v = σ j S`, `S = 12 N (R + 1) s`. A forward step `(1, 0)` moves the
centre by `σ S`, a step `(0, 1)` by `2 σ S`, so every connector moves to the `σ` side.

* `FP`: the parameters; `FP.X`, `FP.cen`, the windows `FP.win`, the site region `FP.reg` and its
  edge set `FP.T`;
* `FP.OK.disjoint_T`: sites in a common residue class modulo `K > 2A + 5`, `K ≥ 7`, use disjoint
  edge sets (site separation);
* `FP.stripReg`, `FP.anchor`: the `N` translated trial strips, pairwise disjoint and inside the
  site region.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.R413

/-- The parameters of the site construction. -/
structure FP where
  b : ℝ
  σ : ℝ
  A : ℝ
  R : ℝ
  s : ℕ
  n : ℕ
  d : ℕ
  N : ℕ
  hw : ℕ

namespace FP

variable (Θ : FP)

/-- The strip spacing unit `W = (R + 1) s`. -/
def W : ℝ := (Θ.R + 1) * Θ.s

/-- The transverse spacing of sites, `S = 12 N W`. -/
def S : ℝ := 12 * Θ.N * Θ.W

/-- The first column of the block of site `v`. -/
def X (v : ℤ × ℤ) : ℤ := (v.1 + v.2) * (Θ.n + Θ.d)

/-- The transverse centre of site `v`. -/
def cen (v : ℤ × ℤ) : ℝ := Θ.σ * (v.1 + 2 * v.2) * Θ.S

/-- A window: within `hw` of column `X₀` and within `S/4 + 2 hw` of the transverse level `c₀`. -/
def win (X₀ : ℤ) (c₀ : ℝ) : Set (ℤ × ℤ) :=
  {y | |y.1 - X₀| ≤ Θ.hw ∧ |rc Θ.b y - c₀| ≤ Θ.S / 4 + 2 * Θ.hw}

/-- The start window of site `v`. -/
def winS (v : ℤ × ℤ) : Set (ℤ × ℤ) := Θ.win (Θ.X v) (Θ.cen v)

/-- The end window of site `v`. -/
def winE (v : ℤ × ℤ) : Set (ℤ × ℤ) := Θ.win (Θ.X v + Θ.n) (Θ.cen v)

/-- The region of site `v`: every edge read by its tests is incident to it. -/
def reg (v : ℤ × ℤ) : Set (ℤ × ℤ) :=
  {y | (Θ.X v : ℝ) - (Θ.A + 1) * Θ.n ≤ y.1 ∧ (y.1 : ℝ) ≤ Θ.X v + (Θ.A + 3) * Θ.n ∧
    |rc Θ.b y - Θ.cen v| ≤ 3 * Θ.S}

/-- The edges read at site `v`. -/
def T (v : ℤ × ℤ) : Set Edge := edgesNear (Θ.reg v)

/-- The strip offsets `o_k = (2k + 1 - N) 3W`, `k < N`. -/
def off (k : ℕ) : ℝ := (2 * k + 1 - Θ.N) * (3 * Θ.W)

/-- The anchor of the `k`-th trial at site `v`. -/
noncomputable def anchor (v : ℤ × ℤ) (k : ℕ) : ℤ × ℤ :=
  (Θ.X v, ⌊Θ.b * Θ.X v + Θ.cen v + Θ.off k⌋)

/-- The region of a trial anchored at `τ`: a translate of the region of (4.4). -/
def stripReg (τ : ℤ × ℤ) : Set (ℤ × ℤ) :=
  {y | -(Θ.A * Θ.n) ≤ ((y.1 - τ.1 : ℤ) : ℝ) ∧ ((y.1 - τ.1 : ℤ) : ℝ) ≤ (1 + Θ.A) * Θ.n ∧
    |rc Θ.b y - rc Θ.b τ| ≤ Θ.R * Θ.s}

/-! ### Basic facts -/

variable {Θ}

/-- The standing conditions on the parameters. -/
structure OK (Θ : FP) : Prop where
  hb : |Θ.b| ≤ 1
  hσ : Θ.σ = 1 ∨ Θ.σ = -1
  hA : 0 < Θ.A
  hR : 0 < Θ.R
  hs : 1 ≤ Θ.s
  hN : 1 ≤ Θ.N
  hhw : Θ.hw ≤ Θ.s
  hd : Θ.d + 4 * Θ.s + 4 ≤ Θ.n

theorem OK.abs_σ (h : Θ.OK) : |Θ.σ| = 1 := by
  rcases h.hσ with h | h <;> simp [h]

theorem OK.W_ge (h : Θ.OK) : (Θ.s : ℝ) ≤ Θ.W := by
  have := h.hR
  have : (0 : ℝ) ≤ Θ.s := by positivity
  unfold W; nlinarith

theorem OK.W_pos (h : Θ.OK) : 0 < Θ.W := by
  have : (1 : ℝ) ≤ Θ.s := by exact_mod_cast h.hs
  linarith [h.W_ge]

theorem OK.S_ge (h : Θ.OK) : 12 * (Θ.s : ℝ) ≤ Θ.S := by
  have h1 : (1 : ℝ) ≤ Θ.N := by exact_mod_cast h.hN
  have := h.W_ge
  have : (0 : ℝ) ≤ Θ.s := by positivity
  unfold S; nlinarith

theorem OK.S_pos (h : Θ.OK) : 0 < Θ.S := by
  have : (1 : ℝ) ≤ Θ.s := by exact_mod_cast h.hs
  linarith [h.S_ge]

theorem abs_rc_sub_le {b : ℝ} (hb : |b| ≤ 1) (y y' : ℤ × ℤ) :
    |rc b y - rc b y'| ≤ |((y.2 - y'.2 : ℤ) : ℝ)| + |((y.1 - y'.1 : ℤ) : ℝ)| := by
  have e : rc b y - rc b y' = ((y.2 - y'.2 : ℤ) : ℝ) - b * ((y.1 - y'.1 : ℤ) : ℝ) := by
    simp only [rc]; push_cast; ring
  rw [e]
  refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
  rw [abs_mul]
  nlinarith [abs_nonneg ((y.1 - y'.1 : ℤ) : ℝ)]

theorem abs_cast_le_of_abs_le {x : ℤ} {c : ℕ} (h : |x| ≤ c) : |(x : ℝ)| ≤ c := by
  rw [← Int.cast_abs]; exact_mod_cast h

/-! ### Separation of sites -/

theorem eq_zero_of_dvd_of_abs_lt {K x : ℤ} (hd : K ∣ x) (hx : |x| < K) : x = 0 := by
  obtain ⟨c, rfl⟩ := hd
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · rw [abs_lt] at hx; nlinarith
  · simp
  · rw [abs_lt] at hx; nlinarith

/-- **Site separation**: distinct sites in a common residue class modulo `K` read
disjoint edge sets, if `K ≥ 2A + 6` and `K ≥ 7`. -/
theorem OK.disjoint_T (h : Θ.OK) {K : ℕ} (hK : 2 * Θ.A + 6 ≤ K) (hK7 : 7 ≤ K) {v w : ℤ × ℤ}
    (hvw : v ≠ w) (h1 : v.1 % (K : ℤ) = w.1 % (K : ℤ)) (h2 : v.2 % (K : ℤ) = w.2 % (K : ℤ)) :
    Disjoint (Θ.T v) (Θ.T w) := by
  rw [Set.disjoint_left]
  intro e hev hew
  simp only [T, edgesNear, mem_iUnion, Finset.mem_coe, exists_prop] at hev hew
  obtain ⟨y, hy, hey⟩ := hev
  obtain ⟨y', hy', hey'⟩ := hew
  -- `y` and `y'` are within sup distance one
  have hyy : |y.1 - y'.1| ≤ 1 ∧ |y.2 - y'.2| ≤ 1 := by
    have hm := mem_of_mem_incEdges hey
    obtain ⟨a1, a2⟩ := mem_of_mem_incEdges' hey' hm
    exact ⟨a1, a2⟩
  obtain ⟨hy1, hy2, hy3⟩ := hy
  obtain ⟨hy1', hy2', hy3'⟩ := hy'
  have hn : (0 : ℝ) ≤ Θ.n := by positivity
  have hnd : (1 : ℝ) ≤ Θ.n + Θ.d := by
    have := h.hd; have := h.hs
    exact_mod_cast (show 1 ≤ Θ.n + Θ.d by omega)
  have hdy1 : |((y.1 - y'.1 : ℤ) : ℝ)| ≤ 1 := by rw [← Int.cast_abs]; exact_mod_cast hyy.1
  have hdy2 : |((y.2 - y'.2 : ℤ) : ℝ)| ≤ 1 := by rw [← Int.cast_abs]; exact_mod_cast hyy.2
  -- the longitudinal indices agree
  set di : ℤ := (v.1 + v.2) - (w.1 + w.2) with hdi
  set dj : ℤ := (v.1 + 2 * v.2) - (w.1 + 2 * w.2) with hdj
  have hKpos : (0 : ℤ) < K := by exact_mod_cast (show 0 < K by omega)
  have hdv1 : (K : ℤ) ∣ v.1 - w.1 := Int.ModEq.dvd h1.symm
  have hdv2 : (K : ℤ) ∣ v.2 - w.2 := Int.ModEq.dvd h2.symm
  have hKdi : (K : ℤ) ∣ di := by
    have : di = (v.1 - w.1) + (v.2 - w.2) := by rw [hdi]; ring
    rw [this]; exact dvd_add hdv1 hdv2
  have hKdj : (K : ℤ) ∣ dj := by
    have : dj = (v.1 - w.1) + 2 * (v.2 - w.2) := by rw [hdj]; ring
    rw [this]; exact dvd_add hdv1 (dvd_mul_of_dvd_right hdv2 2)
  have hXdiff : (Θ.X v : ℝ) - Θ.X w = di * (Θ.n + Θ.d) := by
    simp only [X, hdi]; push_cast; ring
  have hcdiff : Θ.cen v - Θ.cen w = Θ.σ * dj * Θ.S := by
    simp only [cen, hdj]; push_cast; ring
  have hdi0 : di = 0 := by
    refine eq_zero_of_dvd_of_abs_lt hKdi ?_
    have hy1r : ((y.1 - y'.1 : ℤ) : ℝ) = (y.1 : ℝ) - y'.1 := by push_cast; ring
    rw [abs_le] at hdy1
    have hbd : |(di : ℝ)| * (Θ.n + Θ.d) ≤ (2 * Θ.A + 4) * Θ.n + 1 := by
      rw [← abs_of_pos (show (0 : ℝ) < Θ.n + Θ.d by linarith), ← abs_mul, ← hXdiff, abs_le]
      constructor <;> nlinarith [h.hA]
    have hlt : |(di : ℝ)| < 2 * Θ.A + 5 := by
      by_contra hge
      push Not at hge
      have : (2 * Θ.A + 5) * (Θ.n + Θ.d) ≤ |(di : ℝ)| * (Θ.n + Θ.d) :=
        mul_le_mul_of_nonneg_right hge (by linarith)
      have hA0 := h.hA
      have hn4 : (4 : ℝ) ≤ Θ.n := by
        have := h.hd; have := h.hs
        exact_mod_cast (show 4 ≤ Θ.n by omega)
      have hd0 : (0 : ℝ) ≤ Θ.d := by positivity
      have : 0 ≤ Θ.A * Θ.d := by positivity
      nlinarith
    have : |(di : ℝ)| < K := by linarith
    exact_mod_cast this
  have hdj0 : dj = 0 := by
    refine eq_zero_of_dvd_of_abs_lt hKdj ?_
    have hr : |rc Θ.b y - rc Θ.b y'| ≤ 2 := (abs_rc_sub_le h.hb y y').trans (by linarith)
    have hbd : |(dj : ℝ)| * Θ.S ≤ 6 * Θ.S + 2 := by
      have e : |(dj : ℝ)| * Θ.S = |Θ.cen v - Θ.cen w| := by
        rw [hcdiff, abs_mul, abs_mul, h.abs_σ, one_mul, abs_of_pos h.S_pos]
      rw [e]
      have t1 := abs_sub_le (Θ.cen v) (rc Θ.b y) (Θ.cen w)
      have t2 := abs_sub_le (rc Θ.b y) (rc Θ.b y') (Θ.cen w)
      rw [abs_sub_comm] at hy3
      linarith
    have hS := h.S_ge
    have hs1 : (1 : ℝ) ≤ Θ.s := by exact_mod_cast h.hs
    have hlt : |(dj : ℝ)| < 7 := by
      by_contra hge
      push Not at hge
      have : 7 * Θ.S ≤ |(dj : ℝ)| * Θ.S := mul_le_mul_of_nonneg_right hge h.S_pos.le
      linarith
    have hK7' : (7 : ℝ) ≤ K := by exact_mod_cast hK7
    have : |(dj : ℝ)| < K := by linarith
    exact_mod_cast this
  apply hvw
  ext <;> omega

end FP

end AhlbergHoffman.R413
