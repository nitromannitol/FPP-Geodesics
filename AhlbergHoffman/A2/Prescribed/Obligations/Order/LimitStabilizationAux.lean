/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Core.Cocycle
public import AhlbergHoffman.A2.Faces.Core.Calibration
public import AhlbergHoffman.A2.PartA.Obligations.RayBasics
public import AhlbergHoffman.R418.Exist.Hitting
public import AhlbergHoffman.R418.Rayb.Busemann

/-!
# Helpers for `tendsto_family_and_eventually_eq_busemann`

The four possible successors of a vertex are the only candidates for the first step of a represented
end. Every successor other than the unique tight one of the limit cocycle is eventually excluded by
the pointwise convergence; compatibility of the families propagates this to every finite prefix, and
calibration at a common vertex of the two limiting rays gives eventual equality of the values.
-/

@[expose] public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

open AhlbergHoffman.R418.Exist

/-- The first steps of the approximating ends eventually agree with the first step of the limit end. -/
theorem limitStabilization_eventually_first_step {ω : Config} (hω : IsMetricConfig ω)
    {Hs : ℕ → ℤ × ℤ → ℕ → ℤ × ℤ} {H : ℤ × ℤ → ℕ → ℤ × ℤ} (hHs : ∀ n, IsRepresentedEnd ω (Hs n))
    (hH : IsRepresentedEnd ω H) {Bs : ℕ → ℤ × ℤ → ℤ × ℤ → ℝ} {B : ℤ × ℤ → ℤ × ℤ → ℝ}
    (hBs : ∀ n, IsBusemann ω (Hs n 0) (Bs n)) (hB : IsBusemann ω (H 0) B)
    (hlim : ∀ x y : ℤ × ℤ, Tendsto (fun n => Bs n x y) atTop (𝓝 (B x y))) (x : ℤ × ℤ) :
    ∀ᶠ n in atTop, Hs n x 1 = H x 1 := by
  classical
  have hprops (n : ℕ) :=
    AhlbergHoffman.A2.PartA.coalescing_family_busemann hω (hHs n).1 (hHs n).2 (hBs n)
  obtain ⟨-, -, htight⟩ := AhlbergHoffman.A2.PartA.coalescing_family_busemann hω hH.1 hH.2 hB
  have hexclude : ∀ᶠ n in atTop, ∀ i : Fin 4,
      Bs n x (x + Planar.unitVec i) = (ω (nbrEdge x i) : ℝ) → x + Planar.unitVec i = H x 1 := by
    refine eventually_all.mpr fun i => ?_
    by_cases hi : x + Planar.unitVec i = H x 1
    · exact Eventually.of_forall fun _ _ => hi
    · have hne : B x (x + Planar.unitVec i) ≠ (ω (nbrEdge x i) : ℝ) := by
        intro heq
        exact hi ((htight x _).mp ⟨grid_adj_add_unitVec x i, heq⟩)
      have hev : ∀ᶠ n in atTop, Bs n x (x + Planar.unitVec i) ≠ (ω (nbrEdge x i) : ℝ) :=
        (hlim x (x + Planar.unitVec i)).eventually (isClosed_singleton.isOpen_compl.mem_nhds hne)
      exact hev.mono fun _ hn heq => (hn heq).elim
  filter_upwards [hexclude] with n hn
  have ht := ((hprops n).2.2 x (Hs n x 1)).mpr rfl
  obtain ⟨i, hi⟩ := exists_unitVec_of_adj ht.1
  have hweight : Bs n x (x + Planar.unitVec i) = (ω (nbrEdge x i) : ℝ) := by
    simpa only [hi, nbrEdge] using ht.2
  exact hi.trans (hn i hweight)

/-- Every finite prefix of the approximating ends eventually agrees with that of the limit end. -/
theorem limitStabilization_eventually_prefix {ω : Config} (hω : IsMetricConfig ω)
    {Hs : ℕ → ℤ × ℤ → ℕ → ℤ × ℤ} {H : ℤ × ℤ → ℕ → ℤ × ℤ} (hHs : ∀ n, IsRepresentedEnd ω (Hs n))
    (hH : IsRepresentedEnd ω H) {Bs : ℕ → ℤ × ℤ → ℤ × ℤ → ℝ} {B : ℤ × ℤ → ℤ × ℤ → ℝ}
    (hBs : ∀ n, IsBusemann ω (Hs n 0) (Bs n)) (hB : IsBusemann ω (H 0) B)
    (hlim : ∀ x y : ℤ × ℤ, Tendsto (fun n => Bs n x y) atTop (𝓝 (B x y))) (x : ℤ × ℤ) (k : ℕ) :
    ∀ᶠ n in atTop, Hs n x k = H x k := by
  have hprops (n : ℕ) :=
    AhlbergHoffman.A2.PartA.coalescing_family_busemann hω (hHs n).1 (hHs n).2 (hBs n)
  obtain ⟨-, htail, -⟩ := AhlbergHoffman.A2.PartA.coalescing_family_busemann hω hH.1 hH.2 hB
  induction k with
  | zero => exact Eventually.of_forall fun n => ((hHs n).1 x).1.trans (hH.1 x).1.symm
  | succ k ih =>
      filter_upwards [ih, limitStabilization_eventually_first_step hω hHs hH hBs hB hlim (H x k)]
        with n hk hn
      calc
        Hs n x (k + 1) = Hs n (Hs n x k) 1 := ((hprops n).2.1 x k 1).symm
        _ = Hs n (H x k) 1 := by rw [hk]
        _ = H (H x k) 1 := hn
        _ = H x (k + 1) := htail x k 1

/-- At each pair the approximating Busemann functions eventually equal the limit one: the prefixes of
the two coalescing limit rays agree through a common merger, where all the functions are calibrated. -/
theorem limitStabilization_eventually_eq {ω : Config} (hω : IsMetricConfig ω)
    {Hs : ℕ → ℤ × ℤ → ℕ → ℤ × ℤ} {H : ℤ × ℤ → ℕ → ℤ × ℤ} (hHs : ∀ n, IsRepresentedEnd ω (Hs n))
    (hH : IsRepresentedEnd ω H) {Bs : ℕ → ℤ × ℤ → ℤ × ℤ → ℝ} {B : ℤ × ℤ → ℤ × ℤ → ℝ}
    (hBs : ∀ n, IsBusemann ω (Hs n 0) (Bs n)) (hB : IsBusemann ω (H 0) B)
    (hlim : ∀ x y : ℤ × ℤ, Tendsto (fun n => Bs n x y) atTop (𝓝 (B x y))) (x y : ℤ × ℤ) :
    ∀ᶠ n in atTop, Bs n x y = B x y := by
  have hprops (n : ℕ) :=
    AhlbergHoffman.A2.PartA.coalescing_family_busemann hω (hHs n).1 (hHs n).2 (hBs n)
  obtain ⟨hBall, -, -⟩ := AhlbergHoffman.A2.PartA.coalescing_family_busemann hω hH.1 hH.2 hB
  obtain ⟨i, j, hij⟩ := hH.2 x y
  have hmeet : H x i = H y j := by simpa only [add_zero] using hij 0
  have hBx : B x (H x i) = (passageTime ω x (H x i) : ℝ) := by
    simpa only [(hH.1 x).1] using
      AhlbergHoffman.R418.isBusemann_calibration (hBall x) (hH.1 x).2 (Nat.zero_le i)
  have hBy : B y (H x i) = (passageTime ω y (H x i) : ℝ) := by
    simpa only [(hH.1 y).1, hmeet] using
      AhlbergHoffman.R418.isBusemann_calibration (hBall y) (hH.1 y).2 (Nat.zero_le j)
  filter_upwards [limitStabilization_eventually_prefix hω hHs hH hBs hB hlim x i,
    limitStabilization_eventually_prefix hω hHs hH hBs hB hlim y j] with n hx hy
  have hBnx : Bs n x (H x i) = (passageTime ω x (H x i) : ℝ) := by
    simpa only [((hHs n).1 x).1, hx] using
      AhlbergHoffman.R418.isBusemann_calibration ((hprops n).1 x) ((hHs n).1 x).2 (Nat.zero_le i)
  have hBny : Bs n y (H x i) = (passageTime ω y (H x i) : ℝ) := by
    simpa only [((hHs n).1 y).1, hy, hmeet] using
      AhlbergHoffman.R418.isBusemann_calibration ((hprops n).1 y) ((hHs n).1 y).2 (Nat.zero_le j)
  have hBnadd := AhlbergHoffman.R418.isBusemann_add (hBs n) x y (H x i)
  have hBadd := AhlbergHoffman.R418.isBusemann_add hB x y (H x i)
  linarith only [hBnadd, hBadd, hBnx, hBny, hBx, hBy]

end AhlbergHoffman.A2.Prescribed
