/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.TheoremC.MonotonicityAuxBasic
public import AhlbergHoffman.A2.PartA.Obligations.Variation

/-!
# The quotient order along four ordered ends

Four rays `A, g, h, Bb` with `EndsCCW A g h` and `EndsCCW A h Bb`, where `A` and `Bb` are
linear to `a` and `b` and `g, h` satisfy the segment estimate, satisfy
`q_n(g) ≤ q_n(h) + ε` eventually, by the non-alternation of four ends.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartA

local notation "Z2" => (ℤ × ℤ)

theorem theoremC_order_eventually {ω : Config} (hω : IsMetricConfig ω)
    {a b : Plane →L[ℝ] ℝ} {w : Z2} (hw : 0 < b (toPlane w) - a (toPlane w))
    {A g h Bb : ℕ → Z2} (hA : A ∈ rays ω (A 0)) (hg : g ∈ rays ω (g 0))
    (hh : h ∈ rays ω (h 0)) (hBb : Bb ∈ rays ω (Bb 0))
    (hAg : EndsCCW A g h) (hAh : EndsCCW A h Bb)
    (hlinA : BusemannLinearTo ω A a) (hlinB : BusemannLinearTo ω Bb b)
    (hsg : theoremCSegment ω a b g) (hsh : theoremCSegment ω a b h) (positive : Bool)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      theoremCQuotient ω g w positive n ≤ theoremCQuotient ω h w positive n + ε := by
  have hw0 : toPlane w ≠ 0 := fun h0 => by simp [h0] at hw
  set δ : ℝ := min (ε / 4) ((b (toPlane w) - a (toPlane w)) / 4) with hδ
  have hδpos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ1 : δ ≤ ε / 4 := min_le_left _ _
  have hδ2 : δ ≤ (b (toPlane w) - a (toPlane w)) / 4 := min_le_right _ _
  have hEA := (theoremC_quotient_tendsto hA.2 hlinA hw0 positive).eventually
    (Ioo_mem_nhds (show a (toPlane w) - δ < a (toPlane w) by linarith)
      (show a (toPlane w) < a (toPlane w) + δ by linarith))
  have hEB := (theoremC_quotient_tendsto hBb.2 hlinB hw0 positive).eventually
    (Ioo_mem_nhds (show b (toPlane w) - δ < b (toPlane w) by linarith)
      (show b (toPlane w) < b (toPlane w) + δ by linarith))
  filter_upwards [hEA, hEB, theoremC_quotient_seg_bounds hw hg.2 hsg positive δ hδpos,
    theoremC_quotient_seg_bounds hw hh.2 hsh positive δ hδpos] with n hnA hnB hng hnh
  by_contra hcon
  rw [not_le] at hcon
  set N : ℝ := ((n + 1 : ℕ) : ℝ) with hN
  have hNpos : 0 < N := by positivity
  have hBA := (theoremC_busemann_and_line_data).2.1 ω A hA.2
  have hBg := (theoremC_busemann_and_line_data).2.1 ω g hg.2
  have hBh := (theoremC_busemann_and_line_data).2.1 ω h hh.2
  have hBB := (theoremC_busemann_and_line_data).2.1 ω Bb hBb.2
  set x := theoremCMinPt positive n w
  set y := theoremCMaxPt positive n w
  have eA : theoremCBusemann ω A x y = N * theoremCQuotient ω A w positive n := by
    rw [theoremC_quotient_eq hBA]; exact Eq.symm (mul_div_cancel₀ _ hNpos.ne')
  have eg : theoremCBusemann ω g x y = N * theoremCQuotient ω g w positive n := by
    rw [theoremC_quotient_eq hBg]; exact Eq.symm (mul_div_cancel₀ _ hNpos.ne')
  have eh : theoremCBusemann ω h x y = N * theoremCQuotient ω h w positive n := by
    rw [theoremC_quotient_eq hBh]; exact Eq.symm (mul_div_cancel₀ _ hNpos.ne')
  have eB : theoremCBusemann ω Bb x y = N * theoremCQuotient ω Bb w positive n := by
    rw [theoremC_quotient_eq hBB]; exact Eq.symm (mul_div_cancel₀ _ hNpos.ne')
  set qA := theoremCQuotient ω A w positive n
  set qg := theoremCQuotient ω g w positive n
  set qh := theoremCQuotient ω h w positive n
  set qB := theoremCQuotient ω Bb w positive n
  have h1 : qA < qg := by linarith [hnA.2, hng.1, hnh.1]
  have h2 : qA < qB := by linarith [hnA.2, hnB.1]
  have h3 : qh < qg := by linarith
  have h4 : qh < qB := by linarith [hnh.1, hnB.1, hng.2]
  set m1 := max qA qh with hm1
  set m2 := min qg qB with hm2
  have hlt : m1 < m2 := max_lt (lt_min h1 h2) (lt_min h3 h4) |> fun h => by
    rw [hm1, hm2]; exact max_lt_iff.mpr ⟨lt_min h1 h2, lt_min h3 h4⟩
  set s0 := (m1 + m2) / 2
  have hs1 : m1 < s0 := by simp only [s0]; linarith
  have hs2 : s0 < m2 := by simp only [s0]; linarith
  have hqA : qA < s0 := lt_of_le_of_lt (le_max_left _ _) hs1
  have hqh : qh < s0 := lt_of_le_of_lt (le_max_right _ _) hs1
  have hqg : s0 < qg := lt_of_lt_of_le hs2 (min_le_left _ _)
  have hqB : s0 < qB := lt_of_lt_of_le hs2 (min_le_right _ _)
  have hall : ∀ i : Fin 4, (![A, g, h, Bb] : Fin 4 → ℕ → Z2) i ∈
      rays ω ((![A, g, h, Bb] : Fin 4 → ℕ → Z2) i 0) := by
    intro i; fin_cases i
    · exact hA
    · exact hg
    · exact hh
    · exact hBb
  have hBall : ∀ i : Fin 4, IsBusemann ω ((![A, g, h, Bb] : Fin 4 → ℕ → Z2) i)
      ((![theoremCBusemann ω A, theoremCBusemann ω g, theoremCBusemann ω h,
        theoremCBusemann ω Bb] : Fin 4 → Z2 → Z2 → ℝ) i) := by
    intro i; fin_cases i
    · exact hBA
    · exact hBg
    · exact hBh
    · exact hBB
  refine not_busemann_alternate hω hall hAg hAh hBall x y (N * s0) ⟨?_, ?_, ?_, ?_⟩
  · show theoremCBusemann ω A x y < N * s0
    rw [eA]; exact mul_lt_mul_of_pos_left hqA hNpos
  · show N * s0 < theoremCBusemann ω g x y
    rw [eg]; exact mul_lt_mul_of_pos_left hqg hNpos
  · show theoremCBusemann ω h x y < N * s0
    rw [eh]; exact mul_lt_mul_of_pos_left hqh hNpos
  · show N * s0 < theoremCBusemann ω Bb x y
    rw [eB]; exact mul_lt_mul_of_pos_left hqB hNpos

end AhlbergHoffman.A2.PartA
