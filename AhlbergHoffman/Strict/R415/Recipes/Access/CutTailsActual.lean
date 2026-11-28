/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Access.Accounting
public import AhlbergHoffman.Strict.R415.Recipes.Access.PhaseTemplates
import Mathlib.Tactic

/-! # `CutTails` for the actual cut field

The same template coupling applies to the local error fields; the cut-error templates have
a fixed range and tail `C_K min(1,t^{-m_*})`.

The inputs are stated on the actual cut objectives `S_c` (locality, measurability,
and a uniform mean bound at every fixed admissible phase assignment, as in the local moment
bounds). From
them: template domination over a fixed finite family, spatial locality of every template,
a residue colouring with disjoint supports, and the fourth-power tail of every template
(separated candidates are independent once the phases are fixed).
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Recipes.Access

open _root_.AhlbergHoffman.Strict.R415.Integrator

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm} {S : Schedule μ}
  {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- The index family of the phase keys of the cut field at a piece center. -/
abbrev CutKeyIndex (D : AccessDesign) (ι₀ : Type) : Type :=
  ↥(cellBox (0, 0) D.localRadius) × Fin (markOffsets D.markRadius).card × ι₀

/-- The phase keys of the cut field at `z`. -/
def cutKey (D : AccessDesign) {ι₀ : Type} (ckey : ℤ × ℤ → ι₀ → WorldKey × (ℤ × ℤ)) (z : Site)
    (i : CutKeyIndex D ι₀) : WorldKey × (ℤ × ℤ) :=
  ckey (siteVec z + (i.1 : ℤ × ℤ) + markOffset D.markRadius i.2.1) i.2.2

/-- The spatial radius of the cut field at a piece center. -/
def cutRadius (D : AccessDesign) (RS : ℕ) : ℕ := D.localRadius + D.markRadius + RS

theorem markOffset_mem (R : ℕ) (j : Fin (markOffsets R).card) :
    markOffset R j ∈ cellBox (0, 0) R :=
  ((markOffsets R).equivFin.symm j).2

/-- A cell box around a point of a box, shifted by a bounded offset, stays in the enlarged box. -/
theorem cellBox_add_subset {z z' d : ℤ × ℤ} {ρ M R : ℕ} (hz' : z' ∈ cellBox z ρ)
    (hd : d ∈ cellBox (0, 0) M) : cellBox (z' + d) R ⊆ cellBox z (ρ + M + R) := by
  rw [mem_cellBox] at hz' hd
  simp only [sub_zero] at hd
  apply cellBox_mono
  simp only [Prod.fst_add, Prod.snd_add]
  constructor
  · have h : |z'.1 + d.1 - z.1| ≤ |z'.1 - z.1| + |d.1| := by
      calc |z'.1 + d.1 - z.1| = |(z'.1 - z.1) + d.1| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    push_cast
    linarith [hz'.1, hd.1]
  · have h : |z'.2 + d.2 - z.2| ≤ |z'.2 - z.2| + |d.2| := by
      calc |z'.2 + d.2 - z.2| = |(z'.2 - z.2) + d.2| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    push_cast
    linarith [hz'.2, hd.2]

omit [IsProbabilityMeasure P] in
/-- The cut envelope is a function of the candidate objective values. -/
theorem cutEnvelope_congr {Ω : Type*} {J : ℕ} (m : ℕ+) {Sx Sy : Fin J → Ω → ℝ≥0}
    (T : Finset (Fin (m : ℕ) → Fin J)) {x y : Ω} (h : ∀ j, Sx j x = Sy j y) :
    cutEnvelope m Sx T x = cutEnvelope m Sy T y := by
  unfold cutEnvelope P4.candidateMaximum P4.candidateMinimum
  simp only [h]

/-! ### Measurability, colouring and tails of the templates -/

theorem siteVec_injective : Function.Injective siteVec := by
  intro z z' h
  simp only [siteVec, Prod.mk.injEq] at h
  apply Subtype.ext
  funext i
  rw [← siteCoord_cast, ← siteCoord_cast]
  fin_cases i
  · exact congrArg (fun x : ℤ => (x : ℝ)) h.1
  · exact congrArg (fun x : ℤ => (x : ℝ)) h.2

/-- The residue colouring of the sites modulo `2R + 1`. -/
def residueColor (R : ℕ) (z : Site) : Fin ((2 * R + 1) * (2 * R + 1)) :=
  ⟨((siteVec z).1 % ((2 * R + 1 : ℕ) : ℤ)).toNat * (2 * R + 1) +
      ((siteVec z).2 % ((2 * R + 1 : ℕ) : ℤ)).toNat, by
    have hQ : (0 : ℤ) < ((2 * R + 1 : ℕ) : ℤ) := by positivity
    have ha : ((siteVec z).1 % ((2 * R + 1 : ℕ) : ℤ)).toNat < 2 * R + 1 := by
      have h0 := Int.emod_nonneg (siteVec z).1 hQ.ne'
      have h1 := Int.emod_lt_of_pos (siteVec z).1 hQ
      omega
    have hb : ((siteVec z).2 % ((2 * R + 1 : ℕ) : ℤ)).toNat < 2 * R + 1 := by
      have h0 := Int.emod_nonneg (siteVec z).2 hQ.ne'
      have h1 := Int.emod_lt_of_pos (siteVec z).2 hQ
      omega
    calc ((siteVec z).1 % ((2 * R + 1 : ℕ) : ℤ)).toNat * (2 * R + 1) +
          ((siteVec z).2 % ((2 * R + 1 : ℕ) : ℤ)).toNat
        < ((siteVec z).1 % ((2 * R + 1 : ℕ) : ℤ)).toNat * (2 * R + 1) + (2 * R + 1) := by omega
      _ = (((siteVec z).1 % ((2 * R + 1 : ℕ) : ℤ)).toNat + 1) * (2 * R + 1) := by ring
      _ ≤ (2 * R + 1) * (2 * R + 1) := Nat.mul_le_mul_right _ ha⟩

theorem residue_eq_of_color {R : ℕ} {x y : ℤ}
    (h : (x % ((2 * R + 1 : ℕ) : ℤ)).toNat = (y % ((2 * R + 1 : ℕ) : ℤ)).toNat) :
    ((2 * R + 1 : ℕ) : ℤ) ∣ x - y := by
  have hQ : (0 : ℤ) < ((2 * R + 1 : ℕ) : ℤ) := by positivity
  have hx := Int.emod_nonneg x hQ.ne'
  have hy := Int.emod_nonneg y hQ.ne'
  have heq : x % ((2 * R + 1 : ℕ) : ℤ) = y % ((2 * R + 1 : ℕ) : ℤ) := by omega
  exact Int.ModEq.dvd heq.symm |>.trans (by simp)

theorem two_mul_lt_of_dvd {R : ℕ} {d : ℤ} (hd : ((2 * R + 1 : ℕ) : ℤ) ∣ d) (hne : d ≠ 0) :
    2 * (R : ℤ) < |d| := by
  have h := Int.le_of_dvd (abs_pos.2 hne) ((dvd_abs _ _).2 hd)
  push_cast at h
  linarith

/-- Distinct sites of the same colour are more than `2R` apart in sup-distance. -/
theorem two_mul_lt_of_residueColor {R : ℕ} {z z' : Site} (hne : z ≠ z')
    (hcol : residueColor R z = residueColor R z') :
    2 * (R : ℤ) < max |(siteVec z).1 - (siteVec z').1| |(siteVec z).2 - (siteVec z').2| := by
  have hv := Fin.ext_iff.1 hcol
  simp only [residueColor] at hv
  set a := ((siteVec z).1 % ((2 * R + 1 : ℕ) : ℤ)).toNat
  set b := ((siteVec z).2 % ((2 * R + 1 : ℕ) : ℤ)).toNat
  set a' := ((siteVec z').1 % ((2 * R + 1 : ℕ) : ℤ)).toNat
  set b' := ((siteVec z').2 % ((2 * R + 1 : ℕ) : ℤ)).toNat
  have hQ : (0 : ℤ) < ((2 * R + 1 : ℕ) : ℤ) := by positivity
  have hb : b < 2 * R + 1 := by
    have h0 := Int.emod_nonneg (siteVec z).2 hQ.ne'
    have h1 := Int.emod_lt_of_pos (siteVec z).2 hQ
    omega
  have hb' : b' < 2 * R + 1 := by
    have h0 := Int.emod_nonneg (siteVec z').2 hQ.ne'
    have h1 := Int.emod_lt_of_pos (siteVec z').2 hQ
    omega
  have hQn : 0 < 2 * R + 1 := by omega
  have hdiv : a = a' := by
    have h1 : (a * (2 * R + 1) + b) / (2 * R + 1) = a := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hQn, Nat.div_eq_of_lt hb, zero_add]
    have h2 : (a' * (2 * R + 1) + b') / (2 * R + 1) = a' := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hQn, Nat.div_eq_of_lt hb', zero_add]
    rw [← h1, ← h2, hv]
  have hmod : b = b' := by
    have h1 : (a * (2 * R + 1) + b) % (2 * R + 1) = b := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]
    have h2 : (a' * (2 * R + 1) + b') % (2 * R + 1) = b' := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb']
    rw [← h1, ← h2, hv]
  have hvne : siteVec z ≠ siteVec z' := fun h => hne (siteVec_injective h)
  by_cases h1 : (siteVec z).1 = (siteVec z').1
  · have h2 : (siteVec z).2 ≠ (siteVec z').2 := fun h2 => hvne (Prod.ext h1 h2)
    have hd := residue_eq_of_color hmod
    exact lt_max_of_lt_right (two_mul_lt_of_dvd hd (sub_ne_zero.2 h2))
  · have hd := residue_eq_of_color hdiv
    exact lt_max_of_lt_left (two_mul_lt_of_dvd hd (sub_ne_zero.2 h1))

/-- The colouring of the cut templates. -/
def cutColorCount (D : AccessDesign) (RS : ℕ) : ℕ+ :=
  ⟨(2 * cutRadius D RS + 1) * (2 * cutRadius D RS + 1), by positivity⟩

/-- A union bound for a finite sum of nonnegative variables. -/
theorem measure_sum_gt_le {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) {ι : Type*}
    (s : Finset ι) (hs : s.Nonempty) (X : ι → Ω → ℝ≥0) (t : ℝ) :
    Q {ω | t < ((∑ i ∈ s, X i ω : ℝ≥0) : ℝ)} ≤ ∑ i ∈ s, Q {ω | t / s.card < (X i ω : ℝ)} := by
  have hcard : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  have hsub : {ω | t < ((∑ i ∈ s, X i ω : ℝ≥0) : ℝ)} ⊆
      ⋃ i ∈ s, {ω | t / s.card < (X i ω : ℝ)} := by
    intro ω hω
    by_contra hcon
    simp only [mem_iUnion, not_exists, mem_ofPred_eq, not_lt] at hcon
    have hle : ((∑ i ∈ s, X i ω : ℝ≥0) : ℝ) ≤ t := by
      push_cast
      calc ∑ i ∈ s, (X i ω : ℝ) ≤ ∑ _i ∈ s, t / s.card := Finset.sum_le_sum fun i hi => hcon i hi
        _ = t := by rw [Finset.sum_const, nsmul_eq_mul]; field_simp
    exact absurd hω (not_lt.2 hle)
  exact (measure_mono hsub).trans (measure_biUnion_finset_le s _)

theorem card_cellBox (c : ℤ × ℤ) (R : ℕ) : (cellBox c R).card = (2 * R + 1) * (2 * R + 1) := by
  simp only [cellBox, Finset.card_product, Int.card_Icc]
  have h1 : (c.1 + R + 1 - (c.1 - R)).toNat = 2 * R + 1 := by omega
  have h2 : (c.2 + R + 1 - (c.2 - R)).toNat = 2 * R + 1 := by omega
  rw [h1, h2]

/-- The fourth-power tail constant of the cut templates. -/
def cutTailConstant (D : AccessDesign) (A₀ : ℝ) : ℝ :=
  (((2 * D.localRadius + 1) * (2 * D.localRadius + 1) : ℕ) : ℝ) ^ 5 *
    ((((markOffsets D.markRadius).card : ℝ) * A₀) ^ (D.candidates : ℕ) + 1)

end AhlbergHoffman.Strict.R415.Recipes.Access
