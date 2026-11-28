/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.IdealAux.Compat
public import AhlbergHoffman.A2.PartB.IdealAux.Suffix

/-!
# Cut-order facts for the bracketing step of the ideal cut lemma

Cut-order facts for rays from one root in the reference sector, and the identification of a
prefix limit toward a ray that coalesces with a ray from the root.
-/

@[expose] public section

open Set Filter
open AhlbergHoffman.Planar

namespace AhlbergHoffman.A2.PartB.Ideal

/-- A prefix limit toward a ray coalescing with a ray `g` from the root is `g`. -/
theorem prefixLimit_eq_of_coalesce {ω : Config} (hω : IsMetricConfig ω) {x : ℤ × ℤ}
    {r g k : ℕ → ℤ × ℤ} (hg : g ∈ rays ω x) (hc : Coalesce r g)
    (hk : IsGeodesicPrefixLimit ω x r k) : k = g := by
  obtain ⟨i, j, hij⟩ := hc
  funext m
  obtain ⟨N, ⟨p, hp, hlen, hagree⟩, hN⟩ :=
    ((hk m).and_eventually (eventually_ge_atTop (i + m))).exists
  have hend : p.getVert p.length = g (j + (N - i)) := by
    rw [SimpleGraph.Walk.getVert_length]
    have := hij (N - i)
    rwa [Nat.add_sub_cancel' (by omega : i ≤ N)] at this
  obtain ⟨-, hpre⟩ := R418.Trap.walk_eq_ray_of_getVert_eq hω.2.2 hp hg le_rfl hend
  exact (hagree m le_rfl).symm.trans (hpre m hlen.le)

section Sector

variable {ω : Config} {𝒰 : Set (ℕ → ℤ × ℤ)} {FL FU FE G : ℤ × ℤ → ℕ → ℤ × ℤ}

/-- Nothing in the sector lies strictly below the lower reference in the cut order. -/
theorem not_cut_lt_FL (env : CompatEnv ω 𝒰 FL FU FE G) {x : ℤ × ℤ} {b : ℕ → ℤ × ℤ}
    (hb : b ∈ rays ω x) (hs : EndsIcc (FL x) (FU x) b) : ¬ EndsCCW (FE x) b (FL x) := by
  intro h
  rcases hs with hc | hc | ho
  · rw [(coalesce_iff_eq_of_mem_rays env.metric hb (env.refs x).1).1 hc] at h
    exact PartA.not_endsCCW_same h.rotate.rotate
  · rw [(coalesce_iff_eq_of_mem_rays env.metric hb (env.refs x).2.1).1 hc] at h
    exact (env.ext x).rotate.not_swap h
  · exact (cut_FL_lt (env.ext x) ho).not_swap h

/-- Nothing in the sector lies strictly above the upper reference in the cut order. -/
theorem not_cut_FU_lt (env : CompatEnv ω 𝒰 FL FU FE G) {x : ℤ × ℤ} {b : ℕ → ℤ × ℤ}
    (hb : b ∈ rays ω x) (hs : EndsIcc (FL x) (FU x) b) : ¬ EndsCCW (FE x) (FU x) b := by
  intro h
  rcases hs with hc | hc | ho
  · rw [(coalesce_iff_eq_of_mem_rays env.metric hb (env.refs x).1).1 hc] at h
    exact (env.ext x).rotate.not_swap h
  · rw [(coalesce_iff_eq_of_mem_rays env.metric hb (env.refs x).2.1).1 hc] at h
    exact PartA.not_endsCCW_same h.rotate.rotate
  · exact (cut_lt_FU (env.ext x) ho).not_swap h

theorem cut_FL_lt_of_endsIcc (env : CompatEnv ω 𝒰 FL FU FE G) {x : ℤ × ℤ} {b : ℕ → ℤ × ℤ}
    (hb : b ∈ rays ω x) (hs : EndsIcc (FL x) (FU x) b) (hne : b ≠ FL x) :
    EndsCCW (FE x) (FL x) b := by
  rcases hs with hc | hc | ho
  · exact (hne ((coalesce_iff_eq_of_mem_rays env.metric hb (env.refs x).1).1 hc)).elim
  · rw [(coalesce_iff_eq_of_mem_rays env.metric hb (env.refs x).2.1).1 hc]
    exact (env.ext x).rotate
  · exact cut_FL_lt (env.ext x) ho

theorem cut_lt_FU_of_endsIcc (env : CompatEnv ω 𝒰 FL FU FE G) {x : ℤ × ℤ} {b : ℕ → ℤ × ℤ}
    (hb : b ∈ rays ω x) (hs : EndsIcc (FL x) (FU x) b) (hne : b ≠ FU x) :
    EndsCCW (FE x) b (FU x) := by
  rcases hs with hc | hc | ho
  · rw [(coalesce_iff_eq_of_mem_rays env.metric hb (env.refs x).1).1 hc]
    exact (env.ext x).rotate
  · exact (hne ((coalesce_iff_eq_of_mem_rays env.metric hb (env.refs x).2.1).1 hc)).elim
  · exact cut_lt_FU (env.ext x) ho

end Sector

/-- A strict counterclockwise triple inside a cut interval is increasing in the cut order. -/
theorem cut_of_cyc {ω : Config} (hω : IsMetricConfig ω) {x : ℤ × ℤ} {E a k h : ℕ → ℤ × ℤ}
    (hE : E ∈ rays ω x) (ha : a ∈ rays ω x) (hk : k ∈ rays ω x) (hh : h ∈ rays ω x)
    (hEah : EndsCCW E a h) (hakh : EndsCCW a k h) :
    EndsCCW E a k ∧ EndsCCW E k h := by
  have hkE : k ≠ E := by
    rintro rfl
    exact hEah.not_swap hakh.rotate
  have haE : a ≠ E := hEah.distinct.1.symm
  have hhE : h ≠ E := hEah.distinct.2.2.symm
  have hak : EndsCCW E a k := by
    rcases cut_order_total hω hE hk ha hkE haE with (he | ho) | (he | ho)
    · exact (hakh.distinct.1 he.symm).elim
    · exact (hakh.rotate.not_swap (Transfer.endsCCW_trans_at_cut ho hEah)).elim
    · exact (hakh.distinct.1 he).elim
    · exact ho
  refine ⟨hak, ?_⟩
  rcases cut_order_total hω hE hk hh hkE hhE with (he | ho) | (he | ho)
  · exact (hakh.distinct.2.1 he).elim
  · exact ho
  · exact (hakh.distinct.2.1 he.symm).elim
  · exact (hakh.not_swap (Transfer.endsCCW_trans_at_cut hEah ho)).elim

end AhlbergHoffman.A2.PartB.Ideal
