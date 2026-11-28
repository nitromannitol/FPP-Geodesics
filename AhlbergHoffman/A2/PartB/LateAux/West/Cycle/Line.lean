/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module
public import AhlbergHoffman.A2.PartB.LateAux.West.Cycle.ArcLemmas
public import AhlbergHoffman.A2.PartB.LateAux.Confine.Staircase
/-!
# Straight lattice rays in the south cone

A lattice axis ray `z + t e` whose direction `e` and starting point `z` both lie in the closed
south cone `{im ≤ -|re|}` of the rotated frame stays in this cone, and its sup norm does not decrease.
-/
@[expose] public section
open AhlbergHoffman AhlbergHoffman.Planar
namespace AhlbergHoffman.A2.PartB.Late

/-- The axis ray from `z` in the direction `e`. -/
def lineFn (z e : ℤ × ℤ) (t : ℕ) : ℤ × ℤ := (z.1 + (t : ℤ) * e.1, z.2 + (t : ℤ) * e.2)

theorem lineFn_adj {z e : ℤ × ℤ} (he : IsUnitStep e) (t : ℕ) :
    squareLattice.Adj (lineFn z e t) (lineFn z e (t + 1)) := by
  rw [squareLattice_adj_iff]
  unfold lineFn
  rcases he with rfl | rfl | rfl | rfl <;> simp <;> omega

/-- The south cone is closed under adding positive multiples. -/
theorem cc_lineFn (w : ℂ) (z e : ℤ × ℤ) (t : ℕ) :
    w * cc (lineFn z e t) = w * cc z + (t : ℂ) * (w * cc e) := by
  apply Complex.ext <;> simp [lineFn, cc] <;> ring

theorem cone_lineFn {w : ℂ} {z e : ℤ × ℤ} (hz : (w * cc z).im ≤ -|(w * cc z).re|)
    (he : (w * cc e).im ≤ -|(w * cc e).re|) (t : ℕ) :
    (w * cc (lineFn z e t)).im ≤ -|(w * cc (lineFn z e t)).re| := by
  rw [cc_lineFn]
  have e1 : (w * cc z + (t : ℂ) * (w * cc e)).re = (w * cc z).re + (t : ℝ) * (w * cc e).re := by
    simp
  have e2 : (w * cc z + (t : ℂ) * (w * cc e)).im = (w * cc z).im + (t : ℝ) * (w * cc e).im := by
    simp
  rw [e1, e2]
  have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have h1 := abs_add_le (w * cc z).re ((t : ℝ) * (w * cc e).re)
  rw [abs_mul, abs_of_nonneg ht] at h1
  nlinarith

/-- The inner product of two points of the south cone is nonnegative. -/
theorem dot_nonneg {w : ℂ} (hw0' : w ≠ 0) {z e : ℤ × ℤ} (hz : (w * cc z).im ≤ -|(w * cc z).re|)
    (he : (w * cc e).im ≤ -|(w * cc e).re|) : 0 ≤ (z.1 : ℝ) * e.1 + (z.2 : ℝ) * e.2 := by
  have h1 : (w * cc z).re * (w * cc e).re + (w * cc z).im * (w * cc e).im =
      Complex.normSq w * ((z.1 : ℝ) * e.1 + (z.2 : ℝ) * e.2) := by
    simp only [Complex.mul_re, Complex.mul_im, cc, Complex.normSq_apply]; ring
  have hw : (w * cc z).re * (w * cc e).re + (w * cc z).im * (w * cc e).im ≥ 0 := by
    have a1 := abs_nonneg (w * cc z).re
    have a2 := abs_nonneg (w * cc e).re
    have b1 : |(w * cc z).re| ≤ -(w * cc z).im := by linarith
    have b2 : |(w * cc e).re| ≤ -(w * cc e).im := by linarith
    have c1 := neg_abs_le (w * cc z).re
    have c2 := le_abs_self (w * cc z).re
    have : (w * cc z).re * (w * cc e).re ≥ -(|(w * cc z).re| * |(w * cc e).re|) := by
      rw [← abs_mul]; exact neg_abs_le _
    nlinarith [mul_le_mul b1 b2 a2 (by linarith)]
  have hpos : 0 < Complex.normSq w := Complex.normSq_pos.mpr hw0'
  rw [h1] at hw
  exact nonneg_of_mul_nonneg_right (by linarith) hpos

theorem nrm_lineFn {w : ℂ} (hw : w ≠ 0) {z e : ℤ × ℤ} (he : IsUnitStep e)
    (hz : (w * cc z).im ≤ -|(w * cc z).re|) (hec : (w * cc e).im ≤ -|(w * cc e).re|) (t : ℕ) :
    nrm z ≤ nrm (lineFn z e t) ∧ (t : ℤ) ≤ nrm (lineFn z e t) := by
  have hd := dot_nonneg hw hz hec
  have hd' : 0 ≤ z.1 * e.1 + z.2 * e.2 := by exact_mod_cast hd
  unfold nrm lineFn
  simp only [abs_eq_max_neg]
  rcases he with rfl | rfl | rfl | rfl <;> simp at hd' ⊢ <;> omega

theorem nrm_smul_unit {e : ℤ × ℤ} (he : IsUnitStep e) (c : ℤ) (hc : 0 ≤ c) :
    nrm (c * e.1, c * e.2) = c := by
  unfold nrm
  simp only [abs_eq_max_neg]
  rcases he with rfl | rfl | rfl | rfl <;> simp <;> omega

theorem cc_smul_unit (w : ℂ) (c : ℤ) (e : ℤ × ℤ) :
    w * cc (c * e.1, c * e.2) = (c : ℂ) * (w * cc e) := by
  apply Complex.ext <;> simp [cc] <;> ring

theorem cone_smul {w : ℂ} {e : ℤ × ℤ} (hec : (w * cc e).im ≤ -|(w * cc e).re|) (c : ℤ)
    (hc : 0 ≤ c) :
    (w * cc (c * e.1, c * e.2)).im ≤ -|(w * cc (c * e.1, c * e.2)).re| := by
  rw [cc_smul_unit]
  have e1 : ((c : ℂ) * (w * cc e)).re = (c : ℝ) * (w * cc e).re := by simp
  have e2 : ((c : ℂ) * (w * cc e)).im = (c : ℝ) * (w * cc e).im := by simp
  rw [e1, e2, abs_mul, abs_of_nonneg (by exact_mod_cast hc : (0 : ℝ) ≤ c)]
  nlinarith [(by exact_mod_cast hc : (0 : ℝ) ≤ c)]

theorem exists_line_walk {z e : ℤ × ℤ} (he : IsUnitStep e) (T : ℕ) :
    ∃ Q : squareLattice.Walk z (lineFn z e T), ∀ v ∈ Q.support, ∃ t ≤ T, lineFn z e t = v := by
  refine ⟨(((seqWalk (lineFn z e) (lineFn_adj he) 0 T).copy (by simp [lineFn]) (by simp)) :
    squareLattice.Walk z (lineFn z e T)), fun v hv => ?_⟩
  rw [SimpleGraph.Walk.support_copy, mem_support_seqWalk_iff] at hv
  obtain ⟨j, hj, hjv⟩ := hv
  exact ⟨j, hj, by simpa using hjv⟩

theorem exists_seq_walk {f : ℕ → ℤ × ℤ} (hadj : ∀ n, squareLattice.Adj (f n) (f (n + 1)))
    (i k : ℕ) :
    ∃ γ : squareLattice.Walk (f i) (f (i + k)), ∀ v ∈ γ.support, ∃ j ≤ k, f (i + j) = v :=
  ⟨seqWalk f hadj i k, fun _ hv => (mem_support_seqWalk_iff f hadj i k).1 hv⟩

theorem not_mem_Icc_of_lt_nrm {S : ℤ} {z : ℤ × ℤ} (h : S < nrm z) :
    z ∉ Set.Icc ((-S, -S) : ℤ × ℤ) (S, S) := by
  intro hz
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hz
  unfold nrm at h
  simp only [abs_eq_max_neg] at h
  omega

theorem mem_Icc_of_nrm_le {S : ℤ} {z : ℤ × ℤ} (h : nrm z ≤ S) :
    z ∈ Set.Icc ((-S, -S) : ℤ × ℤ) (S, S) := by
  unfold nrm at h
  simp only [abs_eq_max_neg] at h
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only <;> omega

end AhlbergHoffman.A2.PartB.Late
