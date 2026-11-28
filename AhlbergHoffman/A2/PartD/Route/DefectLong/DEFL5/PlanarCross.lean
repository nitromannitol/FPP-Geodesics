/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Route.DefectLong.DEFL5.PlanarAxial

/-!
# The crossing property of walks from boundary sites (DEFL5)
-/

@[expose] public section

open Filter Set SimpleGraph
open scoped Topology

namespace AhlbergHoffman.A2.PartD

section Cross

variable {s u : ℤ × ℤ → ℤ}

/-- Generic crossing: a walk from a lower site to a ray above meets a walk from a higher site to a
ray below. -/
theorem cross_generic (D : StripData s u) {N : ℤ} (z : ℤ → ℤ × ℤ) (hzs : ∀ i, s (z i) = N)
    (hzu : ∀ i j, i < j → u (z i) < u (z j)) {H : Set (ℤ × ℤ)} (hH : ∀ v ∈ H, N ≤ s v)
    {i j : ℤ} (hij : i < j) {f g : ℕ → ℤ × ℤ} {l k : ℕ} (P : grid.Walk (z i) (f l))
    (Q : grid.Walk (z j) (g k)) (hf : ∀ m, grid.Adj (f m) (f (m + 1)))
    (hg : ∀ m, grid.Adj (g m) (g (m + 1))) (hfs : Tendsto (fun m => s (f m)) atTop atTop)
    (hgs : Tendsto (fun m => s (g m)) atTop atTop) (hP : ∀ v ∈ P.support, v ∈ H)
    (hQ : ∀ v ∈ Q.support, v ∈ H) (hfH : ∀ m, l ≤ m → f m ∈ H) (hgH : ∀ m, k ≤ m → g m ∈ H)
    (hbel : EventuallyBelowG s u g f) :
    ∃ v, (v ∈ P.support ∨ ∃ m, l ≤ m ∧ f m = v) ∧ (v ∈ Q.support ∨ ∃ m, k ≤ m ∧ g m = v) := by
  obtain ⟨M0, hM0⟩ := eventually_atTop.1 hbel
  obtain ⟨T1, hT1⟩ := Planar.exists_bound_list P.support s
  obtain ⟨T2, hT2⟩ := Planar.exists_bound_list Q.support s
  obtain ⟨T3, hT3⟩ := Planar.exists_bound_range (fun m => s (f m)) l
  obtain ⟨T4, hT4⟩ := Planar.exists_bound_range (fun m => s (g m)) k
  set M := max (max M0 T1) (max T2 (max T3 T4)) with hM
  have hMM0 : M0 ≤ M := by omega
  obtain ⟨μf, hμf, hμf1, hμf2⟩ := firstHitG_spec D hf hfs (M := M)
    (by have : s (f 0) < T3 := hT3 0 (Nat.zero_le _); omega)
  obtain ⟨μg, hμg, hμg1, hμg2⟩ := firstHitG_spec D hg hgs (M := M)
    (by have : s (g 0) < T4 := hT4 0 (Nat.zero_le _); omega)
  have hμl : l < μf := by
    by_contra h; push Not at h; have : s (f μf) < T3 := hT3 μf h; omega
  have hμk : k < μg := by
    by_contra h; push Not at h; have : s (g μg) < T4 := hT4 μg h; omega
  have ePf : l + (μf - l) = μf := by omega
  have ePg : k + (μg - k) = μg := by omega
  have hPs : ∀ v ∈ (P.append (Planar.seqWalk f hf l (μf - l))).support, N ≤ s v ∧ s v ≤ M := by
    intro v hv
    rw [Walk.mem_support_append_iff] at hv
    rcases hv with hv | hv
    · exact ⟨hH v (hP v hv), by have := hT1 v hv; omega⟩
    · obtain ⟨j', hj, rfl⟩ := (Planar.mem_support_seqWalk_iff f hf l (μf - l)).1 hv
      refine ⟨hH _ (hfH _ (by omega)), ?_⟩
      rcases Nat.lt_or_ge (l + j') μf with h2 | h2
      · have := hμf2 _ h2; omega
      · have : l + j' = μf := by omega
        rw [this]; omega
  have hQs : ∀ v ∈ (Q.append (Planar.seqWalk g hg k (μg - k))).support, N ≤ s v ∧ s v ≤ M := by
    intro v hv
    rw [Walk.mem_support_append_iff] at hv
    rcases hv with hv | hv
    · exact ⟨hH v (hQ v hv), by have := hT2 v hv; omega⟩
    · obtain ⟨j', hj, rfl⟩ := (Planar.mem_support_seqWalk_iff g hg k (μg - k)).1 hv
      refine ⟨hH _ (hgH _ (by omega)), ?_⟩
      rcases Nat.lt_or_ge (k + j') μg with h2 | h2
      · have := hμg2 _ h2; omega
      · have : k + j' = μg := by omega
        rw [this]; omega
  have hlt := hM0 M hMM0
  obtain ⟨v, hvP, hvQ⟩ := D.strip (P.append (Planar.seqWalk f hf l (μf - l)))
    (Q.append (Planar.seqWalk g hg k (μg - k))) hPs hQs (hzs i) (hzs j)
    (by rw [ePf]; exact hμf1) (by rw [ePg]; exact hμg1) (hzu i j hij)
    (by rw [ePf, ePg, ← hμf, ← hμg]; exact hlt)
  refine ⟨v, ?_, ?_⟩
  · rw [Walk.mem_support_append_iff] at hvP
    rcases hvP with h | h
    · exact Or.inl h
    · obtain ⟨j', hj, hj'⟩ := (Planar.mem_support_seqWalk_iff f hf l (μf - l)).1 h
      exact Or.inr ⟨l + j', by omega, hj'⟩
  · rw [Walk.mem_support_append_iff] at hvQ
    rcases hvQ with h | h
    · exact Or.inl h
    · obtain ⟨j', hj, hj'⟩ := (Planar.mem_support_seqWalk_iff g hg k (μg - k)).1 h
      exact Or.inr ⟨k + j', by omega, hj'⟩

end Cross

theorem nCoord_bdrySite_axial {n : ℤ × ℤ} (hn : IsAxial n) (t : ℤ × ℤ) (i : ℤ) :
    nCoord n (bdrySite n t i) = n.1 * t.1 + n.2 * t.2 := by
  rcases hn with rfl | rfl | rfl | rfl <;> simp [bdrySite, tangent, nCoord]

theorem tCoord_bdrySite_lt_axial {n : ℤ × ℤ} (hn : IsAxial n) (t : ℤ × ℤ) {i j : ℤ} (h : i < j) :
    tCoord n (bdrySite n t i) < tCoord n (bdrySite n t j) := by
  rcases hn with rfl | rfl | rfl | rfl <;> simp [bdrySite, tangent, tCoord] <;> omega

/-- The planar facts for an axial normal. -/
theorem halfPlanePlanar_axial {n : ℤ × ℤ} (hn : IsAxial n) (t : ℤ × ℤ) : HalfPlanePlanar n t where
  total := fun _f _g hf hg hfs hgs hd => eventuallyBelowG_or (stripData_axial hn) hf hg hfs hgs hd
  congr_left := fun _f _f' _g hf hfs h => eventuallyBelowG_congr_left (stripData_axial hn) hf hfs h
  congr_right := fun _f _g _g' hg hgs h => eventuallyBelowG_congr_right (stripData_axial hn) hg hgs h
  cross := fun _i _j hij _f _g _l _k P Q _ _ _ _ _ _ hf hg hfs hgs hP hQ hfH hgH hbel =>
    cross_generic (stripData_axial hn) (N := n.1 * t.1 + n.2 * t.2) (bdrySite n t)
      (nCoord_bdrySite_axial hn t) (fun _a _b hab => tCoord_bdrySite_lt_axial hn t hab)
      (fun _v hv => hv) hij P Q hf hg hfs hgs hP hQ hfH hgH hbel

end AhlbergHoffman.A2.PartD
