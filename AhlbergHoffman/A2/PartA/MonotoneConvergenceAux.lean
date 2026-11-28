/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.MonotoneConvergenceAuxGraph

/-!
# Finite stabilization from convergence to a coalescing family's Busemann function

There are only four possible successors. Every successor other than the unique
tight one for the limit cocycle is eventually excluded. Compatibility propagates
this equality to each finite prefix. Calibration at a common vertex of the two
limiting rays then gives eventual equality of the Busemann values.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartA

open R418.Exist

theorem tendsto_and_eventually_eq_busemann_of_tendsto {ω : Config} (hω : IsMetricConfig ω)
    {Hs : ℕ → (ℤ × ℤ) → ℕ → ℤ × ℤ} {H : (ℤ × ℤ) → ℕ → ℤ × ℤ}
    (hHs : ∀ n x, Hs n x ∈ rays ω x) (hH : ∀ x, H x ∈ rays ω x)
    (hcoalHs : ∀ n x y, Coalesce (Hs n x) (Hs n y))
    (hcoalH : ∀ x y, Coalesce (H x) (H y))
    {Bs : ℕ → (ℤ × ℤ) → (ℤ × ℤ) → ℝ} {B : (ℤ × ℤ) → (ℤ × ℤ) → ℝ}
    (hBs : ∀ n, IsBusemann ω (Hs n 0) (Bs n)) (hB : IsBusemann ω (H 0) B)
    (hlim : ∀ x y, Tendsto (fun n => Bs n x y) atTop (𝓝 (B x y))) :
    (∀ x, Tendsto (fun n => Hs n x) atTop (𝓝 (H x))) ∧
      ∀ x y, ∀ᶠ n in atTop, Bs n x y = B x y := by
  classical
  have hprops (n : ℕ) := coalescing_family_busemann hω (hHs n) (hcoalHs n) (hBs n)
  obtain ⟨hBall, htail, htight⟩ := coalescing_family_busemann hω hH hcoalH hB
  have hfirst (x : ℤ × ℤ) : ∀ᶠ n in atTop, Hs n x 1 = H x 1 := by
    have hexclude : ∀ᶠ n in atTop, ∀ i : Fin 4,
        Bs n x (x + Planar.unitVec i) = (ω (nbrEdge x i) : ℝ) →
          x + Planar.unitVec i = H x 1 := by
      refine eventually_all.mpr fun i => ?_
      by_cases hi : x + Planar.unitVec i = H x 1
      · exact Eventually.of_forall fun _ _ => hi
      · have hne : B x (x + Planar.unitVec i) ≠ (ω (nbrEdge x i) : ℝ) := by
          intro heq
          exact hi ((htight x _).mp ⟨grid_adj_add_unitVec x i, heq⟩)
        have hev : ∀ᶠ n in atTop,
            Bs n x (x + Planar.unitVec i) ≠ (ω (nbrEdge x i) : ℝ) :=
          (hlim x (x + Planar.unitVec i)).eventually
            (isClosed_singleton.isOpen_compl.mem_nhds hne)
        exact hev.mono fun _ hn heq => (hn heq).elim
    filter_upwards [hexclude] with n hn
    have ht := ((hprops n).2.2 x (Hs n x 1)).mpr rfl
    obtain ⟨i, hi⟩ := exists_unitVec_of_adj ht.1
    have hweight : Bs n x (x + Planar.unitVec i) = (ω (nbrEdge x i) : ℝ) := by
      simpa only [hi, nbrEdge] using ht.2
    exact hi.trans (hn i hweight)
  have hpref (x : ℤ × ℤ) (k : ℕ) : ∀ᶠ n in atTop, Hs n x k = H x k := by
    induction k with
    | zero => exact Eventually.of_forall fun n => (hHs n x).1.trans (hH x).1.symm
    | succ k ih =>
        filter_upwards [ih, hfirst (H x k)] with n hk hn
        calc
          Hs n x (k + 1) = Hs n (Hs n x k) 1 := ((hprops n).2.1 x k 1).symm
          _ = Hs n (H x k) 1 := by rw [hk]
          _ = H (H x k) 1 := hn
          _ = H x (k + 1) := htail x k 1
  refine ⟨fun x => tendsto_pi_nhds.mpr fun k =>
    tendsto_const_nhds.congr' ((hpref x k).mono fun _ h => h.symm), ?_⟩
  intro x y
  obtain ⟨i, j, hij⟩ := hcoalH x y
  have hmeet : H x i = H y j := by simpa only [add_zero] using hij 0
  have hBx : B x (H x i) = (passageTime ω x (H x i) : ℝ) := by
    simpa only [(hH x).1] using
      R418.isBusemann_calibration (hBall x) (hH x).2 (Nat.zero_le i)
  have hBy : B y (H x i) = (passageTime ω y (H x i) : ℝ) := by
    simpa only [(hH y).1, hmeet] using
      R418.isBusemann_calibration (hBall y) (hH y).2 (Nat.zero_le j)
  filter_upwards [hpref x i, hpref y j] with n hx hy
  have hBnx : Bs n x (H x i) = (passageTime ω x (H x i) : ℝ) := by
    simpa only [(hHs n x).1, hx] using
      R418.isBusemann_calibration ((hprops n).1 x) (hHs n x).2 (Nat.zero_le i)
  have hBny : Bs n y (H x i) = (passageTime ω y (H x i) : ℝ) := by
    simpa only [(hHs n y).1, hy, hmeet] using
      R418.isBusemann_calibration ((hprops n).1 y) (hHs n y).2 (Nat.zero_le j)
  have hBnadd := R418.isBusemann_add (hBs n) x y (H x i)
  have hBadd := R418.isBusemann_add hB x y (H x i)
  linarith only [hBnadd, hBadd, hBnx, hBny, hBx, hBy]

end AhlbergHoffman.A2.PartA
