/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.R413.Chunk.Path
public import AhlbergHoffman.R418.Rayb.Busemann
public import AhlbergHoffman.Ordinary.Obligations.BothArms.LineExcessAndArmFields
public import AhlbergHoffman.Ordinary.Obligations.BothArms.ExcessAfterLoweringAuxGeometry

/-!
# Helpers: the excess of a line after lowering one of its edges (limit assembly)

The finite excess of `q` through `y` in the lowered configuration equals the old one plus
`d - [d - A₊,N]_+ - [d - A₋,N]_+` once `N` passes the lowered edge; the two arm errors converge to
`A₊(y) = T(y, u) - B⁺(y, u)` and `A₋(y) = T(y, v) - B⁻(y, v)`, and `d - [d - A₊]_+ - [d - A₋]_+ =
min {d, A₊, A₋}` because `A₊ + A₋ ≥ 2 ω e ≥ 2 d` (Part I, Section 12 and (12.2a)).
-/

@[expose] public section

open Filter Topology
open scoped NNReal

namespace AhlbergHoffman.Ordinary.ExcessAfterLoweringAux

/-- The identity `d - [d - A]_+ - [d - B]_+ = min {d, A, B}` when `A` or `B` is at least `d`. -/
theorem min_formula (d A B : ℝ) (h : d ≤ A ∨ d ≤ B) :
    d - max 0 (d - A) - max 0 (d - B) = min d (min A B) := by
  rcases h with h | h <;> simp only [min_def, max_def] <;> split_ifs <;> linarith

variable {ω : Config} {q : ℤ → ℤ × ℤ}

/-- Beyond the lowered edge, `T(u, q N) = ω e + T(v, q N)`. -/
theorem passageTime_forward (hq : IsBigeodesic ω q) (ie : ℕ) (e : Edge)
    (he : (e : Sym2 (ℤ × ℤ)) = s(q (ie : ℤ), q ((ie : ℤ) + 1))) (N : ℕ) (hN : ie + 1 ≤ N) :
    (passageTime ω (q (ie : ℤ)) (q N) : ℝ) = ω e + passageTime ω (q ((ie : ℤ) + 1)) (q N) := by
  have h := passageTime_split hq (a := (ie : ℤ)) (b := (ie : ℤ) + 1) (c := (N : ℤ)) (by omega)
    (by omega)
  rw [h, passageTime_step hq (ie : ℤ) e he]

/-- Behind the lowered edge, `T(v, q (-N)) = ω e + T(u, q (-N))`. -/
theorem passageTime_backward (hq : IsBigeodesic ω q) (ie : ℕ) (e : Edge)
    (he : (e : Sym2 (ℤ × ℤ)) = s(q (ie : ℤ), q ((ie : ℤ) + 1))) (N : ℕ) :
    (passageTime ω (q ((ie : ℤ) + 1)) (q (-(N : ℤ))) : ℝ) =
      ω e + passageTime ω (q (ie : ℤ)) (q (-(N : ℤ))) := by
  have h := passageTime_split hq (a := -(N : ℤ)) (b := (ie : ℤ)) (c := (ie : ℤ) + 1) (by omega)
    (by omega)
  rw [passageTime_symm_real ω (q ((ie : ℤ) + 1)), h, passageTime_step hq (ie : ℤ) e he,
    passageTime_symm_real ω (q (-(N : ℤ))) (q (ie : ℤ))]
  ring

/-- The finite excess after lowering, for `N` beyond the lowered edge. -/
theorem passExcess_update_eq (hq : IsBigeodesic ω q) (ie : ℕ) (e : Edge)
    (he : (e : Sym2 (ℤ × ℤ)) = s(q (ie : ℤ), q ((ie : ℤ) + 1))) (s : ℝ≥0) (hs : s ≤ ω e)
    (y : ℤ × ℤ) (N : ℕ) (hN : ie + 1 ≤ N) :
    passExcess (Function.update ω e s) y (q (-(N : ℤ))) (q N) =
      passExcess ω y (q (-(N : ℤ))) (q N) + ((ω e : ℝ) - s)
        - max 0 (((ω e : ℝ) - s) - ((passageTime ω y (q (ie : ℤ)) : ℝ) +
            passageTime ω (q (ie : ℤ)) (q N) - passageTime ω y (q N)))
        - max 0 (((ω e : ℝ) - s) - ((passageTime ω y (q ((ie : ℤ) + 1)) : ℝ) +
            passageTime ω (q ((ie : ℤ) + 1)) (q (-(N : ℤ))) - passageTime ω y (q (-(N : ℤ))))) := by
  have hz1 := passageTime_forward hq ie e he N hN
  have hz2 := passageTime_backward hq ie e he N
  have hb : (passageTime ω (q (-(N : ℤ))) (q N) : ℝ) = passageTime ω (q (-(N : ℤ))) (q (ie : ℤ)) +
      ω e + passageTime ω (q ((ie : ℤ) + 1)) (q N) := by
    have h := passageTime_split hq (a := -(N : ℤ)) (b := (ie : ℤ)) (c := (N : ℤ)) (by omega)
      (by omega)
    rw [h, hz1]
    ring
  have leg1 := passageTime_update_leg ω e he s hs y (q N) hz1
  have leg2 := passageTime_update_leg ω e (he.trans Sym2.eq_swap) s hs y (q (-(N : ℤ))) hz2
  have span := passageTime_update_span ω e he s hs (q (-(N : ℤ))) (q N) hb
  have s1 := passageTime_symm_real ω (q (-(N : ℤ))) y
  have s2 := passageTime_symm_real (Function.update ω e s) (q (-(N : ℤ))) y
  unfold passExcess
  rw [s1, s2, leg1, leg2, span]
  ring

/-- **The excess of a line after lowering one of its edges (12.2a)** (assembly of `tendsto_passExcess_update`). -/
theorem tendsto_lowered (ω : Config) (q : ℤ → ℤ × ℤ) (hq : IsBigeodesic ω q) (ie : ℕ) (s : ℝ≥0)
    (hs : s ≤ ω (R413.toEdge (q (ie : ℤ)) (q ((ie : ℤ) + 1))))
    (Bp Bm : ℤ × ℤ → ℤ × ℤ → ℝ) (hBp : IsBusemann ω (fun j : ℕ => q j) Bp)
    (hBm : IsBusemann ω (fun j : ℕ => q (-(j : ℤ))) Bm) :
    IsBigeodesic (Function.update ω (R413.toEdge (q (ie : ℤ)) (q ((ie : ℤ) + 1))) s) q ∧
      ∀ y : ℤ × ℤ, Tendsto (fun N : ℕ =>
        passExcess (Function.update ω (R413.toEdge (q (ie : ℤ)) (q ((ie : ℤ) + 1))) s) y
          (q (-(N : ℤ))) (q N)) atTop
        (𝓝 (Bm y (q 0) + Bp y (q 0) + min ((ω (R413.toEdge (q (ie : ℤ)) (q ((ie : ℤ) + 1))) : ℝ) - s)
          (min ((passageTime ω y (q (ie : ℤ)) : ℝ) - Bp y (q (ie : ℤ)))
            ((passageTime ω y (q ((ie : ℤ) + 1)) : ℝ) - Bm y (q ((ie : ℤ) + 1)))))) := by
  have hadj := adj_of_isBigeodesic hq
  have he0 := R413.coe_toEdge (hadj (ie : ℤ))
  generalize R413.toEdge (q (ie : ℤ)) (q ((ie : ℤ) + 1)) = e at he0 hs ⊢
  refine ⟨isBigeodesic_update hq (ie : ℤ) e he0 s hs, fun y => ?_⟩
  have hs' : (s : ℝ) ≤ ω e := by exact_mod_cast hs
  have hstep := passageTime_step hq (ie : ℤ) e he0
  -- the calibration `B⁺(u, v) = ω e` and `B⁻(v, u) = ω e`
  have hBpuv : Bp (q (ie : ℤ)) (q ((ie : ℤ) + 1)) = ω e := by
    refine tendsto_nhds_unique (hBp (q (ie : ℤ)) (q ((ie : ℤ) + 1)))
      (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop (ie + 1)] with k hk
    have := passageTime_forward hq ie e he0 k hk
    linarith
  have hBmvu : Bm (q ((ie : ℤ) + 1)) (q (ie : ℤ)) = ω e := by
    refine tendsto_nhds_unique (hBm (q ((ie : ℤ) + 1)) (q (ie : ℤ)))
      (tendsto_const_nhds.congr' ?_)
    refine Eventually.of_forall fun k => ?_
    have := passageTime_backward hq ie e he0 k
    linarith
  -- lower bounds for the two errors
  have hAp : (ω e : ℝ) + passageTime ω y (q (ie : ℤ)) - passageTime ω y (q ((ie : ℤ) + 1)) ≤
      (passageTime ω y (q (ie : ℤ)) : ℝ) - Bp y (q (ie : ℤ)) := by
    have h1 := R418.isBusemann_add hBp y (q (ie : ℤ)) (q ((ie : ℤ) + 1))
    have h2 := (abs_le.1 (R418.isBusemann_abs_le hBp y (q ((ie : ℤ) + 1)))).2
    linarith
  have hAm : (ω e : ℝ) + passageTime ω y (q ((ie : ℤ) + 1)) - passageTime ω y (q (ie : ℤ)) ≤
      (passageTime ω y (q ((ie : ℤ) + 1)) : ℝ) - Bm y (q ((ie : ℤ) + 1)) := by
    have h1 := R418.isBusemann_add hBm y (q ((ie : ℤ) + 1)) (q (ie : ℤ))
    have h2 := (abs_le.1 (R418.isBusemann_abs_le hBm y (q (ie : ℤ)))).2
    linarith
  have hA : ((ω e : ℝ) - s) ≤ (passageTime ω y (q (ie : ℤ)) : ℝ) - Bp y (q (ie : ℤ)) ∨
      ((ω e : ℝ) - s) ≤ (passageTime ω y (q ((ie : ℤ) + 1)) : ℝ) - Bm y (q ((ie : ℤ) + 1)) := by
    by_contra h
    rw [not_or, not_le, not_le] at h
    have : (0 : ℝ) ≤ s := s.coe_nonneg
    linarith [h.1, h.2]
  -- the three limits
  have hP : Tendsto (fun N : ℕ => passExcess ω y (q (-(N : ℤ))) (q N)) atTop
      (𝓝 (Bm y (q 0) + Bp y (q 0))) :=
    (((tendsto_passExcess_of_isBigeodesic ω q q hq hq).1 y).2 Bp Bm hBp hBm).1
  have hPp : Tendsto (fun N : ℕ => (passageTime ω y (q (ie : ℤ)) : ℝ) +
      passageTime ω (q (ie : ℤ)) (q N) - passageTime ω y (q N)) atTop
      (𝓝 ((passageTime ω y (q (ie : ℤ)) : ℝ) - Bp y (q (ie : ℤ)))) := by
    have := (tendsto_const_nhds (x := (passageTime ω y (q (ie : ℤ)) : ℝ))).sub
      (hBp y (q (ie : ℤ)))
    refine this.congr fun N => ?_
    ring
  have hPm : Tendsto (fun N : ℕ => (passageTime ω y (q ((ie : ℤ) + 1)) : ℝ) +
      passageTime ω (q ((ie : ℤ) + 1)) (q (-(N : ℤ))) - passageTime ω y (q (-(N : ℤ)))) atTop
      (𝓝 ((passageTime ω y (q ((ie : ℤ) + 1)) : ℝ) - Bm y (q ((ie : ℤ) + 1)))) := by
    have := (tendsto_const_nhds (x := (passageTime ω y (q ((ie : ℤ) + 1)) : ℝ))).sub
      (hBm y (q ((ie : ℤ) + 1)))
    refine this.congr fun N => ?_
    ring
  have hmp := (tendsto_const_nhds (x := (0 : ℝ))).max
    ((tendsto_const_nhds (x := ((ω e : ℝ) - s))).sub hPp)
  have hmm := (tendsto_const_nhds (x := (0 : ℝ))).max
    ((tendsto_const_nhds (x := ((ω e : ℝ) - s))).sub hPm)
  have hfull := ((hP.add_const ((ω e : ℝ) - s)).sub hmp).sub hmm
  have key : Bm y (q 0) + Bp y (q 0) + ((ω e : ℝ) - s) -
      max 0 (((ω e : ℝ) - s) - ((passageTime ω y (q (ie : ℤ)) : ℝ) - Bp y (q (ie : ℤ)))) -
      max 0 (((ω e : ℝ) - s) - ((passageTime ω y (q ((ie : ℤ) + 1)) : ℝ) -
        Bm y (q ((ie : ℤ) + 1)))) =
      Bm y (q 0) + Bp y (q 0) + min ((ω e : ℝ) - s)
        (min ((passageTime ω y (q (ie : ℤ)) : ℝ) - Bp y (q (ie : ℤ)))
          ((passageTime ω y (q ((ie : ℤ) + 1)) : ℝ) - Bm y (q ((ie : ℤ) + 1)))) := by
    rw [← min_formula _ _ _ hA]
    ring
  rw [key] at hfull
  refine hfull.congr' ?_
  filter_upwards [eventually_ge_atTop (ie + 1)] with N hN
  exact (passExcess_update_eq hq ie e he0 s hs y N hN).symm

end AhlbergHoffman.Ordinary.ExcessAfterLoweringAux
