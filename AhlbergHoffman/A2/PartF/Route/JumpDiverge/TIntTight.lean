/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.JumpDiverge
public import AhlbergHoffman.A2.PartF.Stmt.ConeMonotone
public import AhlbergHoffman.A2.PartF.Stmt.OneSidedLimits
public import AhlbergHoffman.R418.Basic.Geodesic

/-!
# Tightness forced by zero horizontal jumps

The first vertices above diverging levels eventually
lie beyond every fixed prefix; domination propagates zero defect backwards.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace JumpDivergeAux

theorem tightFor_value {ω : Config} {b : Vertex → Vertex → ℝ} {g : Ray}
    (hc : IsCocycle b) (hg : g ∈ rays ω 0) (ht : TightFor ω b g) (n : ℕ) :
    b 0 (g n) = (passageTime ω 0 (g n) : ℝ) := by
  induction n with
  | zero =>
    have h := hc 0 0 0
    have hT := R418.passageTime_ray_add hg (Nat.zero_le 0) (le_refl 0)
    rw [hg.1] at hT ⊢
    linarith
  | succ n ih =>
    have hT := R418.passageTime_ray_add hg (Nat.zero_le n) (Nat.le_succ n)
    rw [hg.1] at hT
    rw [hc 0 (g n) (g (n + 1)), ih, ht.2 n]
    exact hT.symm

theorem tight_of_later_zero_defect {ω : Config} {b : Vertex → Vertex → ℝ} {g : Ray}
    (hc : IsCocycle b) (hd : IsDominated ω b) (hg : g ∈ rays ω 0)
    {n k : ℕ} (hnk : n ≤ k) (hz : bDefect ω b 0 (g k) ≤ 0) :
    b 0 (g n) = (passageTime ω 0 (g n) : ℝ) := by
  have hT := R418.passageTime_ray_add hg (Nat.zero_le n) hnk
  rw [hg.1] at hT
  have hadd := hc 0 (g n) (g k)
  have hdn := (abs_le.mp (hd 0 (g n))).2
  have hdk := (abs_le.mp (hd (g n) (g k))).2
  change (passageTime ω 0 (g k) : ℝ) - b 0 (g k) ≤ 0 at hz
  linarith

theorem exists_level_past_prefix (g : Ray) (c : ℕ → ℝ)
    (hc : Tendsto c atTop atTop) (n : ℕ) :
    ∃ m, ∀ k, c m ≤ ((g k).2 : ℝ) → n ≤ k := by
  have he : ∀ᶠ m in atTop, ∀ j ∈ Finset.range n, ((g j).2 : ℝ) < c m :=
    (Filter.eventually_all_finset (Finset.range n)).2
      (fun j _ => hc.eventually (eventually_gt_atTop _))
  obtain ⟨m, hm⟩ := he.exists
  refine ⟨m, fun k hk => ?_⟩
  by_contra h
  exact (not_lt_of_ge hk) (hm k (Finset.mem_range.mpr (by omega)))

end JumpDivergeAux

theorem Route.F550 (hF258 : Stmt.F258) (hF219 : Stmt.F219) : Stmt.F550 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO
  filter_upwards [hF258 P hP hμ hQ hC hJ hO, hF219 P hP hμ hQ hC hJ hO]
    with ω h258 h219
  intro H hH hheight ρ hρ
  have hp := h219 ρ hρ (O.Gp ρ ω, O.Bp ρ ω) (Set.mem_insert _ _)
  have hm := h219 ρ hρ (O.Gm ρ ω, O.Bm ρ ω) (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have hHr : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  constructor
  · intro y hy hyt hjump n
    have hreal : Tendsto (fun m => ((y m).1 : ℝ)) atTop atTop :=
      tendsto_intCast_atTop_iff.mpr hyt
    have hlevel : Tendsto (fun m => (1 / 2 : ℝ) * sJ * ((y m).1 : ℝ) - H) atTop atTop := by
      refine tendsto_atTop.2 fun b => ?_
      filter_upwards [hreal.eventually (eventually_ge_atTop (6 * (b + H)))] with m hm
      dsimp only [sJ]
      linarith
    obtain ⟨m, hmn⟩ := JumpDivergeAux.exists_level_past_prefix (O.Gp ρ ω 0) _ hlevel n
    obtain ⟨z₁, z₂, hz₁, _, hle, _⟩ :=
      h258 H hHr 0 (y m) (by simpa using (hy m).1)
        (by simpa using (hy m).2.1) hheight (hy m).2.2 ρ hρ
    obtain ⟨k, hk, hlev, _⟩ := hz₁
    have hnk : n ≤ k := hmn k (by simpa only [Prod.fst_zero, Prod.snd_zero, Int.cast_zero, sub_zero, hk] using hlev)
    have hz : bDefect ω (O.Bm ρ ω) 0 (O.Gp ρ ω 0 k) ≤ 0 := by
      rw [hk]
      have hh := (le_max_left _ _).trans hle
      rw [hjump m, sub_self] at hh
      exact hh
    exact ⟨JumpDivergeAux.tight_of_later_zero_defect hm.1 hm.2.1 (hp.2.2.1 0) hnk hz,
      JumpDivergeAux.tightFor_value hp.1 (hp.2.2.1 0) (hp.2.2.2.1 0) n⟩
  · intro w hw hwt hjump n
    have hreal : Tendsto (fun m => -((w m).1 : ℝ)) atTop atTop :=
      tendsto_neg_atBot_atTop.comp (tendsto_intCast_atBot_iff.mpr hwt)
    have hlevel : Tendsto (fun m => (1 / 2 : ℝ) * sJ * (-((w m).1 : ℝ)) - H) atTop atTop := by
      refine tendsto_atTop.2 fun b => ?_
      filter_upwards [hreal.eventually (eventually_ge_atTop (6 * (b + H)))] with m hm
      dsimp only [sJ]
      linarith
    obtain ⟨m, hmn⟩ := JumpDivergeAux.exists_level_past_prefix (O.Gm ρ ω 0) _ hlevel n
    obtain ⟨z₁, z₂, _, hz₂, hle, _⟩ :=
      h258 H hHr (w m) 0 (by simpa using (hw m).1.symm)
        (by have hh := (hw m).2.1; simp only [Prod.fst_zero, zero_sub]; omega) (hw m).2.2 hheight ρ hρ
    obtain ⟨k, hk, hlev, _⟩ := hz₂
    have hnk : n ≤ k := hmn k (by simpa only [Prod.fst_zero, Prod.snd_zero, Int.cast_zero, zero_sub, sub_zero, hk] using hlev)
    have hz : bDefect ω (O.Bp ρ ω) 0 (O.Gm ρ ω 0 k) ≤ 0 := by
      rw [hk]
      have hh := (le_max_right _ _).trans hle
      rw [hjump m, sub_self] at hh
      exact hh
    exact ⟨JumpDivergeAux.tight_of_later_zero_defect hp.1 hp.2.1 (hm.2.2.1 0) hnk hz,
      JumpDivergeAux.tightFor_value hm.1 (hm.2.2.1 0) (hm.2.2.2.1 0) n⟩

end AhlbergHoffman.A2.PartF
