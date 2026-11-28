/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.FixedSlope.RaysAuxStabilization
public import AhlbergHoffman.A2.PartA.FixedSlope.OrderAux

/-! # Restricted minimizers that meet a coalescing reference ray follow its prefix -/

@[expose] public section

open Filter Set
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.A2.PartA

local notation "Z2" => (ℤ × ℤ)

/-- A restricted minimizer through a vertex of a restricted ray follows the ray up to it. -/
theorem fixed_prefix_of_mem_ray {ω : Config} (hω : IsMetricConfig ω)
    (hties : fixedNoTies ω) (n : Z2) (hn : n ∈ eightNormals) (a : Z2)
    {R : ℕ → fixedHalfPlane n a} (hR : fixedRestrictedRay ω (fixedHalfPlane n a) R)
    {y : fixedHalfPlane n a} {q : grid.Walk (R 0 : Z2) (y : Z2)}
    (hq : fixedMinimizes ω (fixedHalfPlane n a) q) {l : ℕ} (hl : (R l : Z2) ∈ q.support) :
    l ≤ q.length ∧ ∀ k ≤ l, q.getVert k = (R k : Z2) := by
  classical
  obtain ⟨q0, hq0, hs0, hl0⟩ := fixed_restrictedRay_prefix hR l
  have hq' := fixedMinimizes_takeUntil hq hl
  have he := ((fixed_restricted_metric hω hties n hn a).2.1 (R 0) (R l)).unique hq' hq0
  have hlen : (q.takeUntil (R l : Z2) hl).length = l := by rw [he, hl0]
  refine ⟨hlen ▸ SimpleGraph.Walk.length_takeUntil_le_length q hl, fun k hk => ?_⟩
  have h1 := SimpleGraph.Walk.getVert_takeUntil hl (n := k) (by omega)
  rw [← h1, he, SimpleGraph.Walk.getVert_eq_support_getElem q0 (by omega)]
  simp only [hs0, List.getElem_map, List.getElem_range]


/-- The first vertex of `Rj` on `Ri`, and the tail agreement of the two coalescing rays. -/
theorem fixed_first_merger {ω : Config} (hω : IsMetricConfig ω)
    (hties : fixedNoTies ω) (n : Z2) (hn : n ∈ eightNormals) (a : Z2)
    {Ri Rj : ℕ → fixedHalfPlane n a}
    (hRi : fixedRestrictedRay ω (fixedHalfPlane n a) Ri)
    (hRj : fixedRestrictedRay ω (fixedHalfPlane n a) Rj)
    (hc : Coalesce (fixedUnderlying Ri) (fixedUnderlying Rj)) :
    ∃ l0 m0 : ℕ, Ri l0 = Rj m0 ∧ (∀ m < m0, ∀ l, Ri l ≠ Rj m) ∧
      ∀ d, Ri (l0 + d) = Rj (m0 + d) := by
  classical
  obtain ⟨A, B, hAB⟩ := hc
  have hex : ∃ m, ∃ l, Ri l = Rj m := ⟨B, A, Subtype.ext (hAB 0)⟩
  obtain ⟨l0, hl0⟩ := Nat.find_spec hex
  refine ⟨l0, Nat.find hex, hl0, fun m hm l hl => Nat.find_min hex hm ⟨l, hl⟩, ?_⟩
  set m0 := Nat.find hex
  have hs := fixedRestrictedRay_eq_of_coalesce hω hties n hn a
    (fixed_restrictedRay_suffix hRi l0) (fixed_restrictedRay_suffix hRj m0) hl0
    ⟨A + m0, B + l0, fun k => by
      have h := hAB (l0 + m0 + k)
      calc (Ri (l0 + (A + m0 + k)) : Z2) = Ri (A + (l0 + m0 + k)) := by
            congr 2; omega
        _ = Rj (B + (l0 + m0 + k)) := h
        _ = Rj (m0 + (B + l0 + k)) := by congr 2; omega⟩
  intro d
  exact congrFun hs d


theorem fixed_ray_add_real {ω : Config} {H : Set Z2}
    (hfin : ∀ x y : H, fixedRestrictedTime ω H x y ≠ ⊤)
    {R : ℕ → H} (hR : fixedRestrictedRay ω H R) {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) :
    (fixedRestrictedTime ω H (R i) (R k)).toReal =
      (fixedRestrictedTime ω H (R i) (R j)).toReal +
        (fixedRestrictedTime ω H (R j) (R k)).toReal := by
  rw [fixedRestrictedTime_ray_add hR hij hjk, ENNReal.toReal_add (hfin _ _) (hfin _ _)]

/-- A vertex off a restricted ray has strictly positive excess over the ray's minimizer. -/
theorem fixed_excess_pos {ω : Config} (hω : IsMetricConfig ω)
    (hties : fixedNoTies ω) (n : Z2) (hn : n ∈ eightNormals) (a : Z2)
    {R : ℕ → fixedHalfPlane n a} (hR : fixedRestrictedRay ω (fixedHalfPlane n a) R)
    (z : fixedHalfPlane n a) (l0 : ℕ) (hz : ∀ l, R l ≠ z) :
    (fixedRestrictedTime ω (fixedHalfPlane n a) (R 0) (R l0)).toReal <
      (fixedRestrictedTime ω (fixedHalfPlane n a) (R 0) z).toReal +
        (fixedRestrictedTime ω (fixedHalfPlane n a) z (R l0)).toReal := by
  classical
  have hm := fixed_restricted_metric hω hties n hn a
  have hfin := hm.1
  have htri := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨hfin (R 0) z, hfin z (R l0)⟩)
    (fixedRestrictedTime_triangle (ω := ω) (R 0) z (R l0))
  rw [ENNReal.toReal_add (hfin _ _) (hfin _ _)] at htri
  refine lt_of_le_of_ne htri fun heq => ?_
  obtain ⟨P, hP⟩ := (hm.2.1 (R 0) z).exists
  obtain ⟨Q, hQ⟩ := (hm.2.1 z (R l0)).exists
  have hsum : fixedRestrictedTime ω (fixedHalfPlane n a) (R 0) z +
      fixedRestrictedTime ω (fixedHalfPlane n a) z (R l0) =
      fixedRestrictedTime ω (fixedHalfPlane n a) (R 0) (R l0) := by
    refine (ENNReal.toReal_eq_toReal_iff' ?_ (hfin _ _)).mp ?_
    · exact ENNReal.add_ne_top.mpr ⟨hfin _ _, hfin _ _⟩
    · rw [ENNReal.toReal_add (hfin _ _) (hfin _ _)]; exact heq.symm
  have hPQ : fixedMinimizes ω (fixedHalfPlane n a) (P.append Q) := by
    refine ⟨fun v hv => ?_, ?_⟩
    · rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp hv with h | h
      · exact hP.1 v h
      · exact hQ.1 v h
    · rw [Glue.walkCost_append, ENNReal.coe_add, hP.2, hQ.2, hsum]
  obtain ⟨q0, hq0, hs0, hl0⟩ := fixed_restrictedRay_prefix hR l0
  have he := (hm.2.1 (R 0) (R l0)).unique hPQ hq0
  have hzs : (z : Z2) ∈ (P.append Q).support :=
    (SimpleGraph.Walk.support_subset_support_append_left P Q) P.end_mem_support
  rw [he, hs0, List.mem_map] at hzs
  obtain ⟨l, _, hl⟩ := hzs
  exact hz l (Subtype.ext hl)


theorem fixed_prefix_core {ω : Config} (hω : IsMetricConfig ω)
    (hties : fixedNoTies ω) (n : Z2) (hn : n ∈ eightNormals) (a : Z2)
    {Ri Rj g : ℕ → fixedHalfPlane n a}
    (hRi : fixedRestrictedRay ω (fixedHalfPlane n a) Ri)
    (hRj : fixedRestrictedRay ω (fixedHalfPlane n a) Rj)
    (hc : Coalesce (fixedUnderlying Ri) (fixedUnderlying Rj))
    (K : ℕ) (hK : ∀ k ≤ K, ∀ m, (Ri k : Z2) ≠ (Rj m : Z2))
    (BG Bg : fixedHalfPlane n a → fixedHalfPlane n a → ℝ)
    (hBG : fixedRestrictedLimits ω (fixedHalfPlane n a) Rj BG)
    (hBg : fixedRestrictedLimits ω (fixedHalfPlane n a) g Bg)
    (heq : Bg (Ri 0) (Rj 0) = BG (Ri 0) (Rj 0)) :
    ∀ᶠ t in atTop, ∀ q : grid.Walk (Ri 0 : Z2) (g t : Z2),
      fixedMinimizes ω (fixedHalfPlane n a) q → (∃ m, (Rj m : Z2) ∈ q.support) →
        K < q.length ∧ ∀ k ≤ K, q.getVert k = (Ri k : Z2) := by
  classical
  have hfin := (fixed_restricted_metric hω hties n hn a).1
  obtain ⟨l0, m0, hl0m0, hmin, htail⟩ := fixed_first_merger hω hties n hn a hRi hRj hc
  let d : fixedHalfPlane n a → fixedHalfPlane n a → ℝ :=
    fun u v => (fixedRestrictedTime ω (fixedHalfPlane n a) u v).toReal
  have hBGv : BG (Ri 0) (Rj 0) = d (Ri 0) (Rj m0) - d (Rj 0) (Rj m0) := by
    have hconst : ∀ k ≥ m0, d (Ri 0) (Rj k) - d (Rj 0) (Rj k) =
        d (Ri 0) (Rj m0) - d (Rj 0) (Rj m0) := by
      intro k hk
      have hk' : Rj k = Ri (l0 + (k - m0)) := by
        rw [htail (k - m0), Nat.add_sub_of_le hk]
      have h1 := fixed_ray_add_real hfin hRi (Nat.zero_le l0) (Nat.le_add_right l0 (k - m0))
      have h2 := fixed_ray_add_real hfin hRj (Nat.zero_le m0) hk
      rw [← hk'] at h1
      rw [hl0m0] at h1
      dsimp only [d]
      linarith only [h1, h2]
    exact tendsto_nhds_unique (hBG (Ri 0) (Rj 0))
      (tendsto_const_nhds.congr' (eventually_atTop.2 ⟨m0, fun k hk => (hconst k hk).symm⟩))
  let e : ℕ → ℝ := fun m => d (Ri 0) (Rj m) + d (Rj m) (Rj m0) - d (Ri 0) (Rj m0)
  have hF : ∀ m ≤ m0, d (Ri 0) (Rj m) - d (Rj 0) (Rj m) = BG (Ri 0) (Rj 0) + e m := by
    intro m hm
    have h := fixed_ray_add_real hfin hRj (Nat.zero_le m) hm
    dsimp only [e]
    rw [hBGv]
    dsimp only [d] at h ⊢
    linarith only [h]
  have he : ∀ m < m0, 0 < e m := by
    intro m hm
    have := fixed_excess_pos hω hties n hn a hRi (Rj m) l0
      (fun l hl => hmin m hm l hl)
    dsimp only [e, d]
    rw [hl0m0] at this
    linarith only [this]
  have hevt : ∀ᶠ t in atTop, ∀ m ∈ Finset.range m0,
      d (Ri 0) (g t) - d (Rj 0) (g t) < BG (Ri 0) (Rj 0) + e m := by
    rw [Filter.eventually_all_finset]
    intro m hm
    have hm' := Finset.mem_range.mp hm
    exact (hBg (Ri 0) (Rj 0)).eventually (Iio_mem_nhds (by linarith only [heq, he m hm']))
  filter_upwards [hevt] with t ht q hq ⟨m, hm⟩
  by_cases hmm : m < m0
  · exfalso
    have h1 := fixedMinimizes_sub_le_of_mem_support hfin (y := Rj 0) hq (w := Rj m) hm
    have h2 := hF m hmm.le
    have h3 := ht m (Finset.mem_range.mpr hmm)
    dsimp only [d] at h2 h3
    linarith only [h1, h2, h3]
  · have hmm' : m0 ≤ m := not_lt.mp hmm
    have hk' : Rj m = Ri (l0 + (m - m0)) := by
      rw [htail (m - m0), Nat.add_sub_of_le hmm']
    have hKl : K < l0 := by
      by_contra hl
      exact hK l0 (not_lt.mp hl) m0 (congrArg Subtype.val hl0m0)
    rw [hk'] at hm
    obtain ⟨hlen, hget⟩ := fixed_prefix_of_mem_ray hω hties n hn a hRi hq hm
    exact ⟨by omega, fun k hk => hget k (by omega)⟩

end AhlbergHoffman.A2.PartA
