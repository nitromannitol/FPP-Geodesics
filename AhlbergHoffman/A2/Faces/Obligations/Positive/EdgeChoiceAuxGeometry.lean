/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Faces.Obligations.Calibration.Merger

public section

namespace AhlbergHoffman.A2.Faces

lemma edgeChoice_busemann_all {ω : Config} {H : ℤ × ℤ → ℕ → ℤ × ℤ}
    {B : ℤ × ℤ → ℤ × ℤ → ℝ} (hH : IsRepresentedEnd ω H)
    (hB : IsBusemann ω (H 0) B) (x : ℤ × ℤ) : IsBusemann ω (H x) B :=
  R418.IsBusemann.of_coalesce hB (hH.coalesce 0 x)

lemma edgeChoice_calibrates {ω : Config} {H : ℤ × ℤ → ℕ → ℤ × ℤ}
    {B : ℤ × ℤ → ℤ × ℤ → ℝ} (hH : IsRepresentedEnd ω H)
    (hB : IsBusemann ω (H 0) B) (x : ℤ × ℤ) : Calibrates ω B (H x) :=
  fun _ _ h => R418.isBusemann_calibration (edgeChoice_busemann_all hH hB x) (hH.isRay x) h

lemma edgeChoice_difference_mono {ω : Config} {H : ℤ × ℤ → ℕ → ℤ × ℤ}
    {B C : ℤ × ℤ → ℤ × ℤ → ℝ} {g : ℕ → ℤ × ℤ}
    (hH : IsRepresentedEnd ω H) (hB : IsBusemann ω (H 0) B)
    (hC : IsBusemann ω g C) (x : ℤ × ℤ) :
    Monotone (fun k => B 0 (H x k) - C 0 (H x k)) := by
  intro k l hkl
  have hc := (edgeChoice_calibrates hH hB x) k l hkl
  have hbadd := R418.isBusemann_add hB 0 (H x k) (H x l)
  have hcadd := R418.isBusemann_add hC 0 (H x k) (H x l)
  have hdom := (le_abs_self _).trans (R418.isBusemann_abs_le hC (H x k) (H x l))
  linarith only [hc, hbadd, hcadd, hdom]

lemma edgeChoice_noncoalesce_at {ω : Config} {H G : ℤ × ℤ → ℕ → ℤ × ℤ}
    (hH : IsRepresentedEnd ω H) (hG : IsRepresentedEnd ω G)
    (hne : ¬ Coalesce (H 0) (G 0)) (x : ℤ × ℤ) : H x ≠ G x := by
  intro heq
  obtain ⟨a, b, hab⟩ := hH.coalesce 0 x
  obtain ⟨c, d, hcd⟩ := hG.coalesce x 0
  rw [heq] at hab
  apply hne
  refine ⟨a + c, d + b, fun n => ?_⟩
  rw [show a + c + n = a + (c + n) by omega, hab,
    show b + (c + n) = c + (b + n) by omega, hcd]
  congr 1; omega

lemma edgeChoice_positive_gain {ω : Config} (hω : IsMetricConfig ω)
    {H G : ℤ × ℤ → ℕ → ℤ × ℤ} {B C : ℤ × ℤ → ℤ × ℤ → ℝ}
    (hH : IsRepresentedEnd ω H) (hG : IsRepresentedEnd ω G)
    (hB : IsBusemann ω (H 0) B) (hC : IsBusemann ω (G 0) C)
    (hne : ¬ Coalesce (H 0) (G 0)) (x : ℤ × ℤ) :
    ∃ k, B 0 x - C 0 x < B 0 (H x k) - C 0 (H x k) := by
  have hm := (calibration_merger ω hω G hG C (isCocycle_of_isBusemann hC)
    (isDominated_of_isBusemann hC) (edgeChoice_calibrates hG hC)).2.2
  obtain ⟨k, hk⟩ := hm x (H x) (hH.mem_rays x) (edgeChoice_noncoalesce_at hH hG hne x)
  refine ⟨k, ?_⟩
  have hc := (edgeChoice_calibrates hH hB x) 0 k (Nat.zero_le k)
  rw [hH.apply_zero] at hc
  have hbadd := R418.isBusemann_add hB 0 x (H x k)
  have hcadd := R418.isBusemann_add hC 0 x (H x k)
  linarith only [hk, hc, hbadd, hcadd]

lemma edgeChoice_edge {ω : Config} (hω : IsMetricConfig ω)
    {H G : ℤ × ℤ → ℕ → ℤ × ℤ} {B C : ℤ × ℤ → ℤ × ℤ → ℝ}
    (hH : IsRepresentedEnd ω H) (hG : IsRepresentedEnd ω G)
    (hB : IsBusemann ω (H 0) B) (hC : IsBusemann ω (G 0) C)
    (hne : ¬ Coalesce (H 0) (G 0)) :
    ∃ x y, IsTightSuccessor ω C x y ∧ H x 1 ≠ y ∧
      C 0 x - B 0 x < C 0 y - B 0 y := by
  obtain ⟨-, hcompat, htight⟩ := PartA.coalescing_family_busemann hω hH.1 hH.2 hB
  obtain ⟨-, hgcompat, hgtight⟩ := PartA.coalescing_family_busemann hω hG.1 hG.2 hC
  have hex : ∃ k, H (G 0 k) 1 ≠ G 0 (k + 1) := by
    by_contra hn
    simp only [not_exists, not_not] at hn
    have heq : ∀ k, G 0 k = H 0 k := by
      intro k
      induction k with
      | zero => rw [hH.apply_zero, hG.apply_zero]
      | succ k ih => rw [← hn k, ih, hcompat]
    exact hne ⟨0, 0, fun k => by simpa using (heq k).symm⟩
  obtain ⟨k, hk⟩ := hex
  let x := G 0 k
  let y := G 0 (k + 1)
  have ht : IsTightSuccessor ω C x y := (hgtight x y).2 (hgcompat 0 k 1).symm
  have hcal := (edgeChoice_calibrates hG hC 0) k (k + 1) (Nat.le_succ k)
  have hle : B x y ≤ C x y := by
    exact (le_abs_self _).trans ((isDominated_of_isBusemann hB x y).trans_eq hcal.symm)
  have hlt : B x y < C x y := by
    refine lt_of_le_of_ne hle ?_
    intro he
    exact hk ((htight x y).1 ⟨ht.choose, he.trans ht.choose_spec⟩).symm
  refine ⟨x, y, ht, hk, ?_⟩
  have h1 := R418.isBusemann_add hB 0 x y
  have h2 := R418.isBusemann_add hC 0 x y
  linarith only [h1, h2, hlt]

end AhlbergHoffman.A2.Faces
