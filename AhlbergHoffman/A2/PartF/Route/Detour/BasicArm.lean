/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.Detour
public import AhlbergHoffman.A2.PartD.Route.HeavyEdgesRay

/-!
# Heavy edges on the positive arm

Use the segment between the last inner-box visit and
its next outer-boundary visit. Injectivity makes all its edges distinct.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux PartD

theorem Route.F414 : Stmt.F414 := by
  classical
  intro ω t₀ γ n hn hheavy I Pstar q hq
  let h : ℕ → Vertex := fun k => q k
  have hg : ∀ k, grid.Adj (h k) (h (k + 1)) := fun k => by
    simpa [h] using adj_of_isBigeodesic (Qbi.isBigeodesic hq) k
  have hgeo : IsRay ω h := by simpa [h] using Qbi.isBigeodesic hq 0
  have hinj : Function.Injective h := (Qbi.injective hq).comp Nat.cast_injective
  have hN0 : heavyNorm (h 0) = 0 := by simp [h, Qbi.zero hq, heavyNorm]
  have hle : ∀ k, heavyNorm (h k) ≤ k := fun k => by
    have := heavyNorm_ray_le hg 0 k
    simpa [hN0] using this
  have hfin : ∀ m : ℕ, {k : ℕ | heavyNorm (h k) ≤ m}.Finite := fun m =>
    (heavyNorm_box_finite m).preimage (s := {z : ℤ × ℤ | heavyNorm z ≤ m}) hinj.injOn
  -- last visit of `K_n`
  have hne : {k : ℕ | heavyNorm (h k) ≤ n}.Nonempty :=
    ⟨0, by show heavyNorm (h 0) ≤ n; rw [hN0]; positivity⟩
  set a := sSup {k : ℕ | heavyNorm (h k) ≤ n} with ha
  have ha_mem : heavyNorm (h a) ≤ n := Nat.sSup_mem hne (hfin n).bddAbove
  have ha_max : ∀ k, a < k → (n : ℤ) < heavyNorm (h k) := fun k hk => by
    by_contra hc
    have : k ≤ a := le_csSup (hfin n).bddAbove (not_lt.1 hc)
    omega
  have hNa : heavyNorm (h a) = n := by
    have := heavyNorm_adj (hg a)
    have := ha_max (a + 1) (by omega)
    omega
  have hna : n ≤ a := by
    have := hle a
    omega
  -- first visit of `∂K_{2n}` after `a`
  have hex : ∃ d : ℕ, 2 * (n : ℤ) ≤ heavyNorm (h (a + d)) := by
    obtain ⟨m, hm⟩ := (hfin (2 * n)).bddAbove
    refine ⟨m + 1, ?_⟩
    by_contra hc
    have : a + (m + 1) ≤ m := hm (by simp only [mem_ofPred_eq]; push_cast; omega)
    omega
  obtain ⟨d, hd⟩ : ∃ d, d = Nat.find hex := ⟨_, rfl⟩
  have hd1 : 2 * (n : ℤ) ≤ heavyNorm (h (a + d)) := by rw [hd]; exact Nat.find_spec hex
  have hdmin : ∀ m, m < d → heavyNorm (h (a + m)) < 2 * (n : ℤ) := fun m hm => by
    have := Nat.find_min hex (m := m) (by omega)
    omega
  have hd0 : d ≠ 0 := by
    rintro rfl
    simp only [add_zero] at hd1
    omega
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  have hd2 : heavyNorm (h (a + e)) < 2 * (n : ℤ) := hdmin e (by omega)
  have hdn : heavyNorm (h (a + (e + 1))) = 2 * n := by
    have := heavyNorm_adj (hg (a + e))
    have e1 : a + (e + 1) = a + e + 1 := by omega
    rw [e1] at hd1 ⊢
    omega
  set d := e + 1 with hdd
  have hpath : (raySegment h hg a d).IsPath := by
    rw [SimpleGraph.Walk.isPath_def, Glue.support_raySegment]
    exact (List.nodup_range).map_on (by
      intro i _ j _ hij
      have := hinj hij
      omega)
  have hv := hheavy (h a) (h (a + d)) hNa (by simpa using hdn)
    (raySegment h hg a d) hpath (hgeo.2 a d)
  rw [heavySeg_countP] at hv
  let K := (Finset.range d).filter fun k => t₀ < (ω (heavyRayEdge h hg (a + k)) : ℝ)
  have hinjE : Function.Injective fun k : ℕ => heavyRayEdge h hg (a + k) :=
    (heavyRayEdge_injective hg hinj).comp (add_right_injective a)
  refine ⟨K.image fun k => heavyRayEdge h hg (a + k), ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinjE]
    exact hv
  · intro e he
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 he
    obtain ⟨hk0, hk3⟩ := Finset.mem_filter.1 hk
    have hkd : k < d := Finset.mem_range.1 hk0
    refine ⟨?_, ?_, hk3, a + k, by omega, ?_⟩
    · intro hbox
      have := hbox (h (a + k + 1)) (by simp [heavyRayEdge])
      have h4 := ha_max (a + k + 1) (by omega)
      simp only [heavyNorm] at h4
      omega
    · intro v hv
      have hv' : v = h (a + k) ∨ v = h (a + k + 1) := by
        simpa [heavyRayEdge] using hv
      have b1 : heavyNorm (h (a + k)) ≤ 2 * (n : ℤ) := (hdmin k hkd).le
      have b2 : heavyNorm (h (a + k + 1)) ≤ 2 * (n : ℤ) := by
        rcases Nat.lt_or_ge (k + 1) d with hlt | hge
        · exact (hdmin (k + 1) hlt).le
        · have hkd' : a + k + 1 = a + d := by omega
          rw [hkd', hdn]
      show max |v.1| |v.2| ≤ ((2 * n : ℕ) : ℤ)
      push_cast
      rcases hv' with rfl | rfl
      · exact b1
      · exact b2
    · simp only [h, heavyRayEdge, Nat.cast_add, Nat.cast_one]

end AhlbergHoffman.A2.PartF
