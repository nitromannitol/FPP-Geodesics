/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.CyclicOrderAuxAngles

/-!
# Open neighborhoods preserving strict angular order
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace AhlbergHoffman.A2.PartA

theorem argCCW_pairwise_ne {a b c : ℂ} (h : ArgCCW a b c) :
    a ≠ b ∧ b ≠ c ∧ a ≠ c := by
  have first_ne : ∀ {a b c : ℂ}, ArgCCW a b c → a ≠ b := by
    intro a b c h he
    subst b
    exact h.not_swap h.rotate
  exact ⟨first_ne h, first_ne h.rotate, (first_ne h.rotate.rotate).symm⟩

theorem exists_rotation_im_ne_zero {a b c : ℂ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    ∃ d : ℂ, d ≠ 0 ∧ (a * d).im ≠ 0 ∧ (b * d).im ≠ 0 ∧ (c * d).im ≠ 0 := by
  obtain ⟨t, ht⟩ := (Set.toFinite ({-a.im / a.re, -b.im / b.re, -c.im / c.re} : Set ℝ)).exists_notMem
  have him : ∀ z : ℂ, z ≠ 0 → t ≠ -z.im / z.re → (z * (1 + t * Complex.I)).im ≠ 0 := by
    intro z hz htz he
    have he' : z.im + z.re * t = 0 := by
      simpa only [Complex.mul_im, Complex.add_re, Complex.one_re, Complex.mul_re,
        Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im,
        zero_mul, sub_self, add_zero, Complex.add_im, Complex.one_im, zero_add,
        mul_one, add_comm] using he
    by_cases hr : z.re = 0
    · have hi : z.im = 0 := by simpa only [hr, zero_mul, add_zero] using he'
      exact hz (Complex.ext hr hi)
    · apply htz
      apply (eq_div_iff hr).mpr
      linarith
  refine ⟨1 + t * Complex.I, ?_, him a ha ?_, him b hb ?_, him c hc ?_⟩
  · intro he
    have hr := congrArg Complex.re he
    norm_num at hr
  all_goals intro he; apply ht; simp only [mem_insert_iff, mem_singleton_iff]; tauto

theorem isOpen_argCCW : IsOpen {p : ℂ × ℂ × ℂ | ArgCCW p.1 p.2.1 p.2.2} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro ⟨a, b, c⟩ h
  obtain ⟨d, hd, had, hbd, hcd⟩ := exists_rotation_im_ne_zero h.1 h.2.1 h.2.2.1
  have harg₁ : ContinuousAt (fun p : ℂ × ℂ × ℂ => (p.1 * d).arg) (a, b, c) := by
    apply ContinuousAt.comp' (f := fun p : ℂ × ℂ × ℂ => p.1 * d)
    · exact Complex.continuousAt_arg (Or.inr had)
    · exact (continuous_fst.mul_const d).continuousAt
  have harg₂ : ContinuousAt (fun p : ℂ × ℂ × ℂ => (p.2.1 * d).arg) (a, b, c) := by
    apply ContinuousAt.comp' (f := fun p : ℂ × ℂ × ℂ => p.2.1 * d)
    · exact Complex.continuousAt_arg (Or.inr hbd)
    · exact (continuous_fst.comp continuous_snd |>.mul_const d).continuousAt
  have harg₃ : ContinuousAt (fun p : ℂ × ℂ × ℂ => (p.2.2 * d).arg) (a, b, c) := by
    apply ContinuousAt.comp' (f := fun p : ℂ × ℂ × ℂ => p.2.2 * d)
    · exact Complex.continuousAt_arg (Or.inr hcd)
    · exact (continuous_snd.comp continuous_snd |>.mul_const d).continuousAt
  have hne₁ : ∀ᶠ p : ℂ × ℂ × ℂ in 𝓝 (a, b, c), p.1 ≠ 0 :=
    continuous_fst.continuousAt.eventually_ne h.1
  have hne₂ : ∀ᶠ p : ℂ × ℂ × ℂ in 𝓝 (a, b, c), p.2.1 ≠ 0 :=
    (continuous_fst.comp continuous_snd).continuousAt.eventually_ne h.2.1
  have hne₃ : ∀ᶠ p : ℂ × ℂ × ℂ in 𝓝 (a, b, c), p.2.2 ≠ 0 :=
    (continuous_snd.comp continuous_snd).continuousAt.eventually_ne h.2.2.1
  have hrot := (argCCW_mul_right_iff h.1 h.2.1 h.2.2.1 hd).mpr h
  have hnear : ∀ᶠ p : ℂ × ℂ × ℂ in 𝓝 (a, b, c), ArgCCW (p.1 * d) (p.2.1 * d) (p.2.2 * d) := by
    rcases hrot.2.2.2 with hab | hbc | hca
    · filter_upwards [hne₁, hne₂, hne₃, harg₁.eventually_lt harg₂ hab.1,
        harg₂.eventually_lt harg₃ hab.2] with p hp₁ hp₂ hp₃ hp₁₂ hp₂₃
      exact ⟨mul_ne_zero hp₁ hd, mul_ne_zero hp₂ hd, mul_ne_zero hp₃ hd,
        Or.inl ⟨hp₁₂, hp₂₃⟩⟩
    · filter_upwards [hne₁, hne₂, hne₃, harg₂.eventually_lt harg₃ hbc.1,
        harg₃.eventually_lt harg₁ hbc.2] with p hp₁ hp₂ hp₃ hp₂₃ hp₃₁
      exact ⟨mul_ne_zero hp₁ hd, mul_ne_zero hp₂ hd, mul_ne_zero hp₃ hd,
        Or.inr (Or.inl ⟨hp₂₃, hp₃₁⟩)⟩
    · filter_upwards [hne₁, hne₂, hne₃, harg₃.eventually_lt harg₁ hca.1,
        harg₁.eventually_lt harg₂ hca.2] with p hp₁ hp₂ hp₃ hp₃₁ hp₁₂
      exact ⟨mul_ne_zero hp₁ hd, mul_ne_zero hp₂ hd, mul_ne_zero hp₃ hd,
        Or.inr (Or.inr ⟨hp₃₁, hp₁₂⟩)⟩
  filter_upwards [hne₁, hne₂, hne₃, hnear] with p hp₁ hp₂ hp₃ hp
  exact (argCCW_mul_right_iff hp₁ hp₂ hp₃ hd).mp hp

theorem argCCW_pos_smul_iff {a b c : ℂ} {r s t : ℝ}
    (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) :
    ArgCCW (r • a) (s • b) (t • c) ↔ ArgCCW a b c := by
  have harg (z : ℂ) (q : ℝ) (hq : 0 < q) : (q • z).arg = z.arg :=
    Complex.arg_real_mul z hq
  unfold ArgCCW
  rw [harg a r hr, harg b s hs, harg c t ht]
  constructor
  · rintro ⟨ha, hb, hc, ho⟩
    exact ⟨(smul_ne_zero_iff.mp ha).2, (smul_ne_zero_iff.mp hb).2,
      (smul_ne_zero_iff.mp hc).2, ho⟩
  · rintro ⟨ha, hb, hc, ho⟩
    exact ⟨smul_ne_zero hr.ne' ha, smul_ne_zero hs.ne' hb, smul_ne_zero ht.ne' hc, ho⟩

end AhlbergHoffman.A2.PartA
