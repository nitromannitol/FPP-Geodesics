/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Access.TailBound
public import AhlbergHoffman.Strict.R415.Recipes.Access.Tunnels
public import AhlbergHoffman.Strict.R415.Integrator.HLocal
import Mathlib.Tactic

/-! # The access recipe for `Fields.tail` and H3

The order of choices is: the local access construction and its constants
first, then `F`, then `T`, then the thin width `δ ≤ F⁻²` requested from the
extraction, then `n` large.

`tailOf θ I Y E` is the tail functional of a charged tunnel field `Y` and a
local selected-cut error field `E` on the common world `I.Ω`. The recipe is the
same for every link template. H3 for this field follows from the
two estimates on the actual fields (`TunnelCollection`, `CutTails`) and
the local side conditions `AccessSide`. The actual tunnel and cut-error
fields are inputs here.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.R415.Recipes.Access

open _root_.AhlbergHoffman.Strict.R415.Integrator

/-- Constants of the local access construction, fixed before the scale and the
input road: the thin geometry and its
uniform bounds, the number of test types, the phase templates of tunnels and cut
errors, the sparse spacing, the collection constants and the cut-error tail. -/
structure AccessConstants where
  g : P4.ThinGeometryData
  τ : ℕ
  r : ℕ
  r' : ℕ
  S : ℕ+
  q : ℕ+
  H : ℝ
  c : ℝ
  r₀ : ℝ
  C₀ : ℝ
  C₁ : ℝ
  A : ℝ
  m₀ : ℕ
  r_pos : 0 < r
  r'_pos : 0 < r'
  H_nonneg : 0 ≤ H
  c_nonneg : 0 ≤ c
  r₀_nonneg : 0 ≤ r₀
  A_nonneg : 0 ≤ A

namespace AccessConstants

variable (κ : AccessConstants)

theorem bound_exists : ∃ C : ℝ, 0 < C ∧ ∀ Φ : ℝ, 1 ≤ Φ → ∃ C_F : ℝ, 0 < C_F ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
      (Y : Site → Fin κ.τ → Ω → ℝ≥0) (E : Site → Ω → ℝ≥0),
      TunnelCollection Q Y κ.r κ.S κ.r₀ κ.C₀ κ.C₁ → CutTails Q E κ.r' κ.q κ.A →
      ∀ θ : ThinShape, θ.E ∈ κ.g.matrices → θ.H ≤ κ.H → θ.c ≤ κ.c → θ.m₀ ≤ κ.m₀ →
      0 ≤ θ.δ → θ.δ ≤ 1 / Φ ^ 2 →
      ∀ (N : ℕ) (T : ℝ), (κ.r : ℝ) ≤ T → (κ.r' : ℝ) ≤ T →
        (∫⁻ ω, selectedTail θ N T Y E ω ∂Q) ≤
          ENNReal.ofReal (C * N / Φ + C_F * (N + 1 : ℕ) / T + C_F) :=
  lintegral_selectedTail_le.{0} κ.g κ.r_pos κ.r'_pos κ.S κ.q κ.H_nonneg κ.c_nonneg
    κ.r₀_nonneg κ.A_nonneg κ.m₀

/-- The coefficient of `N/F` in the expected tail, independent of `F`. -/
def coeff : ℝ := Classical.choose κ.bound_exists

theorem coeff_pos : 0 < κ.coeff := (Classical.choose_spec κ.bound_exists).1

/-- The constant `C_F` of the expected tail at compression `Φ ≥ 1`. -/
def coeffF (Φ : ℝ) : ℝ :=
  if hΦ : 1 ≤ Φ then Classical.choose ((Classical.choose_spec κ.bound_exists).2 Φ hΦ) else 1

theorem coeffF_spec {Φ : ℝ} (hΦ : 1 ≤ Φ) : 0 < κ.coeffF Φ ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
      (Y : Site → Fin κ.τ → Ω → ℝ≥0) (E : Site → Ω → ℝ≥0),
      TunnelCollection Q Y κ.r κ.S κ.r₀ κ.C₀ κ.C₁ → CutTails Q E κ.r' κ.q κ.A →
      ∀ θ : ThinShape, θ.E ∈ κ.g.matrices → θ.H ≤ κ.H → θ.c ≤ κ.c → θ.m₀ ≤ κ.m₀ →
      0 ≤ θ.δ → θ.δ ≤ 1 / Φ ^ 2 →
      ∀ (N : ℕ) (T : ℝ), (κ.r : ℝ) ≤ T → (κ.r' : ℝ) ≤ T →
        (∫⁻ ω, selectedTail θ N T Y E ω ∂Q) ≤
          ENNReal.ofReal (κ.coeff * N / Φ + κ.coeffF Φ * (N + 1 : ℕ) / T + κ.coeffF Φ) := by
  unfold coeffF
  simp only [hΦ, ↓reduceDIte]
  exact Classical.choose_spec ((Classical.choose_spec κ.bound_exists).2 Φ hΦ)

/-- The compression of the thin-tail lemma for the extraction error `e`:
`C/F ≤ e/3` (choose `F`). -/
def compression (e : ℝ) : ℝ := max 1 (3 * κ.coeff / e)

theorem one_le_compression (e : ℝ) : 1 ≤ κ.compression e := le_max_left _ _

/-- The thin width requested from the extraction: `δ ≤ F⁻²`. -/
def thinWidth (e : ℝ) : ℝ := 1 / κ.compression e ^ 2

theorem thinWidth_pos (e : ℝ) : 0 < κ.thinWidth e := by
  have h := κ.one_le_compression e
  unfold thinWidth
  positivity

/-- The tail threshold: `T ≥ max(r,r')` and `C_F/T ≤ e/6` ("then `T`"). -/
def threshold (e : ℝ) : ℝ :=
  max (max (κ.r : ℝ) (κ.r' : ℝ)) (6 * κ.coeffF (κ.compression e) / e)

/-- The scale threshold: `C_F ≤ e N / 3` ("then `n` large"). -/
def scale (e : ℝ) : ℕ := ⌈3 * κ.coeffF (κ.compression e) / e⌉₊

end AccessConstants

/-- Shape conditions on the deterministic thin shape: its matrix lies in the
fixed compact family, its constants are within the fixed bounds, and its width is
at most the requested one. -/
structure ShapeAdmissible (κ : AccessConstants) (θ : ThinShape) (e : ℝ) : Prop where
  matrix_mem : θ.E ∈ κ.g.matrices
  H_le : θ.H ≤ κ.H
  c_le : θ.c ≤ κ.c
  m₀_le : θ.m₀ ≤ κ.m₀
  δ_nonneg : 0 ≤ θ.δ
  δ_le : θ.δ ≤ κ.thinWidth e

section Recipe

variable {μ : PlaneNorm} {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ}
  {S : Schedule μ}

/-- **Access recipe for `Fields.tail`**: the tail functional
`H_N` at the run's scale `N = I.N` and threshold `T = I.plan.T`, of the charged
tunnel field `Y` and the local selected-cut error field `E` on `I.Ω`, over all
lists of shape `θ`. The same functional serves every link template; it is not set
to zero off the extraction event. -/
def tailOf (θ : ThinShape) (I : Run P p S) {τ : ℕ} (Y : Site → Fin τ → I.Ω → ℝ≥0)
    (E : Site → I.Ω → ℝ≥0) : Fin (I.plan.links : ℕ) → I.Ω → ℝ≥0∞ :=
  fun _ ω => selectedTail θ I.N I.plan.T Y E ω

/-- Numeric and threshold conditions of the access owner. They concern only the
access constants, the shape requested from the extraction, the plan numbers
`e, T, lengthPower` and a lower bound on `n`. -/
structure AccessSide (κ : AccessConstants) (θ : ThinShape) (I : Run P p S) : Prop where
  e_pos : 0 < I.plan.e
  shape : ShapeAdmissible κ θ I.plan.e
  threshold_le : κ.threshold I.plan.e ≤ I.plan.T
  lengthPower_pos : 1 ≤ I.plan.lengthPower
  scale_le : κ.scale I.plan.e ≤ (I.n : ℕ)

/-- The expected tail of one run, from the two source estimates and the side
conditions: `E H_N ≤ e N`. -/
theorem lintegral_tailOf_le {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    (κ : AccessConstants) (θ : ThinShape) (I : Run P p S)
    (Y : Site → Fin κ.τ → I.Ω → ℝ≥0) (E : Site → I.Ω → ℝ≥0)
    (hY : TunnelCollection (I.Q F) Y κ.r κ.S κ.r₀ κ.C₀ κ.C₁)
    (hE : CutTails (I.Q F) E κ.r' κ.q κ.A) (hside : AccessSide κ θ I)
    (a : Fin (I.plan.links : ℕ)) :
    (∫⁻ ω, tailOf θ I Y E a ω ∂I.Q F) ≤ ENNReal.ofReal (I.plan.e * I.N) := by
  set e := I.plan.e with he_def
  have he : 0 < e := hside.e_pos
  set Φ := κ.compression e with hΦ_def
  have hΦ : 1 ≤ Φ := κ.one_le_compression e
  have hΦ0 : 0 < Φ := zero_lt_one.trans_le hΦ
  obtain ⟨hCF, hbound⟩ := κ.coeffF_spec hΦ
  set C := κ.coeff with hC_def
  have hC : 0 < C := κ.coeff_pos
  set C_F := κ.coeffF Φ with hCF_def
  set T := I.plan.T with hT_def
  have hTthr : κ.threshold e ≤ T := hside.threshold_le
  have hTr : (κ.r : ℝ) ≤ T := (le_max_left _ _).trans ((le_max_left _ _).trans hTthr)
  have hTr' : (κ.r' : ℝ) ≤ T := (le_max_right _ _).trans ((le_max_left _ _).trans hTthr)
  have hT6 : 6 * C_F / e ≤ T := (le_max_right _ _).trans hTthr
  have hr0 : (0 : ℝ) < κ.r := by exact_mod_cast κ.r_pos
  have hT0 : 0 < T := hr0.trans_le hTr
  have hsh := hside.shape
  have hint := hbound (I.Q F) Y E hY hE θ hsh.matrix_mem hsh.H_le hsh.c_le hsh.m₀_le
    hsh.δ_nonneg (by simpa only [AccessConstants.thinWidth] using hsh.δ_le) I.N T hTr hTr'
  refine le_trans (le_of_eq ?_) (hint.trans (ENNReal.ofReal_le_ofReal ?_))
  · rfl
  -- arithmetic: each of the three terms is at most `e N / 3`
  have hN1 : (1 : ℝ) ≤ I.N := by exact_mod_cast I.N_pos
  have hN0 : (0 : ℝ) ≤ I.N := zero_le_one.trans hN1
  have hscale : (κ.scale e : ℝ) ≤ I.N := by
    have h1 : κ.scale e ≤ (I.n : ℕ) := hside.scale_le
    have h2 : (I.n : ℕ) ≤ I.N := by
      unfold Run.N
      calc (I.n : ℕ) = (I.n : ℕ) ^ 1 := (pow_one _).symm
        _ ≤ (I.n : ℕ) ^ I.plan.lengthPower :=
          Nat.pow_le_pow_right I.n.pos hside.lengthPower_pos
    exact_mod_cast h1.trans h2
  have hNbig : 3 * C_F / e ≤ I.N :=
    (Nat.le_ceil _).trans (by simpa only [AccessConstants.scale] using hscale)
  have h1 : C * I.N / Φ ≤ e * I.N / 3 := by
    have hΦ3 : 3 * C / e ≤ Φ := le_max_right _ _
    have hCe : C / Φ ≤ e / 3 := by
      rw [div_le_iff₀ hΦ0]
      rw [div_le_iff₀ he] at hΦ3
      nlinarith
    calc C * I.N / Φ = C / Φ * I.N := by ring
      _ ≤ e / 3 * I.N := mul_le_mul_of_nonneg_right hCe hN0
      _ = e * I.N / 3 := by ring
  have h2 : C_F * (I.N + 1 : ℕ) / T ≤ e * I.N / 3 := by
    have hCT : C_F / T ≤ e / 6 := by
      rw [div_le_iff₀ hT0]
      rw [div_le_iff₀ he] at hT6
      nlinarith
    push_cast
    calc C_F * (I.N + 1) / T = C_F / T * (I.N + 1) := by ring
      _ ≤ e / 6 * (I.N + 1) := mul_le_mul_of_nonneg_right hCT (by linarith)
      _ ≤ e * I.N / 3 := by nlinarith
  have h3 : C_F ≤ e * I.N / 3 := by
    rw [div_le_iff₀ he] at hNbig
    linarith
  linarith

end Recipe

end AhlbergHoffman.Strict.R415.Recipes.Access
