/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core
public import AhlbergHoffman.Statements.BiDir
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.A2.PartA.Obligations.RayBasics
public import AhlbergHoffman.A2.PartA.NonAlternationAuxOrder
public import AhlbergHoffman.R418.Sector.Bigeodesic
public import AhlbergHoffman.R418.Rayb.Supporting
public import AhlbergHoffman.R418.Rayb.Cocycle

/-!
# No bigeodesic with an arm coalescing with a coalescing family
-/

@[expose] public section

open Filter Set

namespace AhlbergHoffman.A2.PartA

theorem not_disjoint_of_coalesce {g h : ℕ → ℤ × ℤ} (hc : Coalesce g h) :
    ¬ Disjoint (range g) (range h) := by
  obtain ⟨i, j, hij⟩ := hc
  have := hij 0
  rw [Set.not_disjoint_iff]
  exact ⟨g (i + 0), ⟨_, rfl⟩, ⟨j + 0, this.symm⟩⟩

/-- Accumulation along `cofinite ℤ` is accumulation along one of the two arms. -/
theorem biDir_arm {g : ℤ → ℤ × ℤ} {u : Plane} (hu : u ∈ biDir g) :
    u ∈ dir (fun k : ℕ => g k) ∨ u ∈ dir (fun k : ℕ => g (-(k : ℤ))) := by
  obtain ⟨hn, hc⟩ := hu
  rw [mapClusterPt_iff_frequently] at hc
  by_contra hcon
  push Not at hcon
  have hf : ¬ MapClusterPt u atTop (fun k : ℕ => unitDir (g k)) := fun h => hcon.1 ⟨hn, h⟩
  have hb : ¬ MapClusterPt u atTop (fun k : ℕ => unitDir (g (-(k : ℤ)))) :=
    fun h => hcon.2 ⟨hn, h⟩
  rw [mapClusterPt_iff_frequently] at hf hb
  push Not at hf hb
  obtain ⟨s, hs, hsf⟩ := hf
  obtain ⟨t, ht, htf⟩ := hb
  have := hc (s ∩ t) (Filter.inter_mem hs ht)
  rw [Int.cofinite_eq, Filter.frequently_sup] at this
  rcases this with h | h
  · rw [Filter.frequently_atBot] at h
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp htf
    obtain ⟨b, hb1, hb2⟩ := h (-(N : ℤ))
    have := hN (-b).toNat (by omega)
    have h3 : g (-(((-b).toNat : ℕ) : ℤ)) = g b := by congr 1; omega
    rw [h3] at this
    exact this hb2.2
  · rw [Filter.frequently_atTop] at h
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hsf
    obtain ⟨b, hb1, hb2⟩ := h (N : ℤ)
    have := hN b.toNat (by omega)
    have h3 : g ((b.toNat : ℕ) : ℤ) = g b := by congr 1; omega
    rw [h3] at this
    exact this hb2.1

/-- Shifts of one path coalesce. -/
theorem coalesce_shift (g : ℤ → ℤ × ℤ) (m m' : ℤ) :
    Coalesce (fun k : ℕ => g (m + k)) (fun k : ℕ => g (m' + k)) := by
  refine ⟨(m' - m).toNat, (m - m').toNat, fun k => ?_⟩
  have : m + (((m' - m).toNat + k : ℕ) : ℤ) = m' + (((m - m').toNat + k : ℕ) : ℤ) := by
    push_cast; omega
  exact congrArg g this

theorem isTightSuccessor_ray_zero {ω : Config} {r : ℕ → ℤ × ℤ} (hr : IsRay ω r)
    {B : ℤ × ℤ → ℤ × ℤ → ℝ} (hB : IsBusemann ω r B) : IsTightSuccessor ω B (r 0) (r 1) := by
  obtain ⟨hadj, hgeo⟩ := hr
  refine ⟨hadj 0, ?_⟩
  have hcal := R418.isBusemann_calibration hB ⟨hadj, hgeo⟩ (Nat.zero_le 1)
  rw [hcal]
  have h := hgeo 0 1
  unfold IsGeodesic at h
  have h2 := R418.Exist.walkCost_raySegment ω r hadj 0 1
  simp at h2
  have : (passageTime ω (r 0) (r 1) : ℝ) = (walkCost ω (raySegment r hadj 0 1) : ℝ) := by
    simpa using congrArg (fun x : NNReal => (x : ℝ)) h.symm
  rw [this, h2]

theorem no_bigeodesic_of_coalesce {ω : Config} (hω : IsMetricConfig ω) {H : ℤ × ℤ → ℕ → ℤ × ℤ}
    (hH : ∀ x, H x ∈ rays ω x) (hcoal : ∀ x y, Coalesce (H x) (H y))
    {B : ℤ × ℤ → ℤ × ℤ → ℝ} (hB : IsBusemann ω (H 0) B)
    (hfin : ∀ y, (ancestors H y).Finite) {g : ℤ → ℤ × ℤ} (hg : IsBigeodesic ω g)
    (hc : Coalesce (fun k : ℕ => g k) (H (g 0))) : False := by
  obtain ⟨-, htail, htight⟩ := coalescing_family_busemann hω hH hcoal hB
  have hr : ∀ m : ℤ, IsRay ω (fun k : ℕ => g (m + k)) := hg
  have hstep : ∀ m : ℤ, H (g m) 1 = g (m + 1) := by
    intro m
    have hc0 : Coalesce (H 0) (fun k : ℕ => g (m + k)) := by
      refine coalesce_trans (hcoal 0 (g 0)) (coalesce_trans (coalesce_symmetric hc) ?_)
      simpa using coalesce_shift g 0 m
    have hBm := R418.IsBusemann.of_coalesce (h := fun k : ℕ => g (m + k)) hB (by obtain ⟨a, b, h⟩ := hc0; exact ⟨a, b, h⟩)
    have := isTightSuccessor_ray_zero (hr m) hBm
    simp only [Nat.cast_zero, add_zero, Nat.cast_one] at this
    exact ((htight _ _).mp this).symm
  have hall : ∀ n : ℕ, ∀ m : ℤ, H (g m) n = g (m + n) := by
    intro n
    induction n with
    | zero => intro m; simpa using (hH (g m)).1
    | succ n ih =>
      intro m
      have := htail (g m) 1 n
      rw [hstep m, ih (m + 1)] at this
      rw [show 1 + n = n + 1 by omega] at this
      rw [← this]; congr 1; push_cast; ring
  have hinj : Set.InjOn g (Iic 0) := by
    intro a ha b hb hab
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have hi := R418.isRay_injective_of_pos hω.1 (hr a) (a₁ := 0) (a₂ := (b - a).toNat)
        (by
          show g (a + (((0 : ℕ)) : ℤ)) = g (a + (((b - a).toNat : ℕ) : ℤ))
          rw [show a + (((b - a).toNat : ℕ) : ℤ) = b by omega]
          simpa using hab)
      omega
    · have hi := R418.isRay_injective_of_pos hω.1 (hr b) (a₁ := 0) (a₂ := (a - b).toNat)
        (by
          show g (b + (((0 : ℕ)) : ℤ)) = g (b + (((a - b).toNat : ℕ) : ℤ))
          rw [show b + (((a - b).toNat : ℕ) : ℤ) = a by omega]
          simpa using hab.symm)
      omega
  have hsub : g '' Iic 0 ⊆ ancestors H (g 0) := by
    rintro _ ⟨m, hm, rfl⟩
    exact ⟨m.natAbs, by rw [hall]; congr 1; simp at hm; omega⟩
  have hfin' : (g '' Iic 0).Finite := (hfin (g 0)).subset hsub
  have := (Set.finite_image_iff hinj).mp hfin'
  exact Set.not_infinite.mpr this (Set.Iic_infinite 0)

end AhlbergHoffman.A2.PartA
