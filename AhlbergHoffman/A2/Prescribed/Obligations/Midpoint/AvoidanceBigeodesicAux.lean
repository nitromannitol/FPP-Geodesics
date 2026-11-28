/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Prescribed.Obligations.Midpoint.AvoidanceBigeodesicAuxWalk
public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.Statements.UnitDir
public import AhlbergHoffman.Statements.ToPlane

/-!
# Extraction of a bigeodesic from geodesics visiting a finite set

Part III, Section 4.4. Given geodesics `ps j` from `xs j` to `zs j` that visit a finite set `S`
and whose endpoints escape, re-index each geodesic so that the visited vertex sits at index `0`,
`q j n = (ps j).getVert (a j + n)` (constant beyond the two ends of the walk). The paths `q j` lie in a
compact product of finite boxes, so they have a cluster point `γ : ℤ → ℤ²`. Both ends of the walks escape,
so every window of `γ` is a window of a geodesic walk, hence `γ` is a bigeodesic; the forward suffix from
`γ (-i)` is a prefix limit of geodesics to the terminals `zs j`.
-/

public section

open Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- A visited vertex `v` of bounded size on a walk from `x` to `y` with both endpoints far away is far from
both ends of the walk: the index `a` and the remaining length `length - a` are at least `j / 2 - R`. -/
theorem avoidanceBigeodesic_far {x y : ℤ × ℤ} (p : grid.Walk x y) {a : ℕ} (ha : a ≤ p.length)
    {R j : ℕ} (hv1 : ((p.getVert a).1).natAbs ≤ R) (hv2 : ((p.getVert a).2).natAbs ≤ R)
    (hx : (j : ℝ) ≤ ‖toPlane x‖) (hy : (j : ℝ) ≤ ‖toPlane y‖) :
    (j : ℤ) ≤ 2 * R + 2 * a ∧ (j : ℤ) ≤ 2 * R + 2 * ((p.length - a : ℕ) : ℤ) := by
  have hx' : (j : ℤ) ≤ |x.1| + |x.2| := by
    have := hx.trans (R418.norm_toPlane_le_abs_add_abs x)
    exact_mod_cast this
  have hy' : (j : ℤ) ≤ |y.1| + |y.2| := by
    have := hy.trans (R418.norm_toPlane_le_abs_add_abs y)
    exact_mod_cast this
  obtain ⟨h1, h2⟩ := avoidanceBigeodesic_visit_far_start p a
  obtain ⟨h3, h4⟩ := avoidanceBigeodesic_visit_far_end p ha
  rw [abs_le] at h1 h2 h3 h4
  rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs] at hx' hy'
  omega

/-- A point of a tail of the terminal filter: if `j ≥ J`, `j ≥ 2 J + 3`, `j ≤ ‖z‖` and `ẑ` is within
`1 / (j + 1)` of `u`, then `z ∈ terminalTail {u} (J + 1)`. -/
theorem avoidanceBigeodesic_mem_tail {u : Plane} {z : ℤ × ℤ} {j J : ℕ} (hJ : 2 * J + 3 ≤ j)
    (hz : (j : ℝ) ≤ ‖toPlane z‖) (hzu : ‖unitDir z - u‖ < 1 / ((j : ℝ) + 1)) :
    z ∈ terminalTail {u} (J + 1) := by
  refine ⟨?_, ?_⟩
  · have h : (j : ℤ) ≤ |z.1| + |z.2| := by
      have := hz.trans (R418.norm_toPlane_le_abs_add_abs z)
      exact_mod_cast this
    rcases le_total |z.1| |z.2| with h' | h'
    · rw [max_eq_right h']
      push_cast
      omega
    · rw [max_eq_left h']
      push_cast
      omega
  · rw [Metric.infDist_singleton, dist_eq_norm]
    refine hzu.trans_le ?_
    refine one_div_le_one_div_of_le (by positivity) ?_
    have : (J : ℝ) ≤ j := by exact_mod_cast (by omega : J ≤ j)
    push_cast
    linarith

/-- The cylinder of a two-sided path: a neighbourhood of `γ` in the product topology. -/
theorem avoidanceBigeodesic_cylinder_mem_nhds (γ : ℤ → ℤ × ℤ) (N : ℕ) :
    {f : ℤ → ℤ × ℤ | ∀ n : ℤ, -(N : ℤ) ≤ n → n ≤ N → f n = γ n} ∈ 𝓝 γ := by
  have : {f : ℤ → ℤ × ℤ | ∀ n : ℤ, -(N : ℤ) ≤ n → n ≤ N → f n = γ n} =
      ⋂ n ∈ Finset.Icc (-(N : ℤ)) N, {f : ℤ → ℤ × ℤ | f n = γ n} := by
    ext f
    simp only [Finset.mem_Icc, mem_ofPred_eq, mem_iInter, and_imp]
  rw [this, Filter.biInter_finset_mem]
  intro n _
  exact (continuous_apply n).continuousAt.preimage_mem_nhds
    ((isOpen_discrete ({γ n} : Set (ℤ × ℤ))).mem_nhds rfl)

/-- **Extraction of a bigeodesic** (Part III, Section 4.4), for any configuration: geodesics
`ps j` between escaping sites that visit the finite set `S` have a two-sided cluster path `γ`, which is a
bigeodesic through `S` whose forward suffixes are prefix limits of geodesics to terminals `z → {u}`. -/
theorem avoidanceBigeodesic_main (ω : Config) (u : Plane) (S : Finset (ℤ × ℤ))
    (hfail : ∀ j : ℕ, ∃ x z : ℤ × ℤ, (j : ℝ) ≤ ‖toPlane x‖ ∧ (j : ℝ) ≤ ‖toPlane z‖ ∧
      ‖unitDir z - u‖ < 1 / ((j : ℝ) + 1) ∧
      ∃ p : grid.Walk x z, IsGeodesic ω p ∧ ∃ v ∈ S, v ∈ p.support) :
    ∃ γ : ℤ → ℤ × ℤ, IsBigeodesic ω γ ∧ γ 0 ∈ S ∧
      ∀ i : ℕ, (fun k : ℕ => γ ((k : ℤ) - i)) ∈ prefixLimitSet ω (γ (-(i : ℤ))) {u} := by
  classical
  obtain ⟨R, hR⟩ : ∃ R : ℕ, ∀ v ∈ S, v.1.natAbs ≤ R ∧ v.2.natAbs ≤ R :=
    ⟨S.sup fun v => max v.1.natAbs v.2.natAbs, fun v hv =>
      ⟨le_trans (le_max_left _ _) (Finset.le_sup (f := fun v : ℤ × ℤ => max v.1.natAbs v.2.natAbs) hv),
        le_trans (le_max_right _ _) (Finset.le_sup (f := fun v : ℤ × ℤ => max v.1.natAbs v.2.natAbs) hv)⟩⟩
  choose xs zs hxs hzs hzu ps hps vs hvS hvp using hfail
  choose a ha1 ha2 using fun j => SimpleGraph.Walk.mem_support_iff_exists_getVert.1 (hvp j)
  -- the two-sided re-indexing of the walks through the visited vertex
  obtain ⟨q, hq⟩ : ∃ q : ℕ → ℤ → ℤ × ℤ, ∀ j n, q j n = (ps j).getVert ((a j : ℤ) + n).toNat :=
    ⟨fun j n => (ps j).getVert ((a j : ℤ) + n).toNat, fun _ _ => rfl⟩
  -- compactness: the paths lie in a product of finite boxes
  let B : ℤ → Set (ℤ × ℤ) := fun n =>
    Icc (-((R : ℤ) + n.natAbs)) ((R : ℤ) + n.natAbs) ×ˢ Icc (-((R : ℤ) + n.natAbs)) ((R : ℤ) + n.natAbs)
  have hBc : IsCompact (Set.pi univ B) :=
    isCompact_univ_pi fun n => ((Set.finite_Icc _ _).prod (Set.finite_Icc _ _)).isCompact
  have hqB : ∀ j, q j ∈ Set.pi univ B := by
    intro j n _
    have hv := hR (vs j) (hvS j)
    obtain ⟨h1, h2⟩ := avoidanceBigeodesic_getVert_lip (ps j) (a j) ((a j : ℤ) + n).toNat
    rw [ha1 j] at h1 h2
    rw [abs_le] at h1 h2
    simp only [B, hq, mem_prod, mem_Icc]
    omega
  obtain ⟨γ, -, hγ⟩ := hBc.exists_mapClusterPt_of_frequently (l := atTop) (f := q)
    (Filter.Eventually.of_forall hqB).frequently
  have hagree : ∀ N : ℕ, ∃ᶠ j in atTop, ∀ n : ℤ, -(N : ℤ) ≤ n → n ≤ N → q j n = γ n :=
    fun N => (mapClusterPt_iff_frequently.1 hγ) _ (avoidanceBigeodesic_cylinder_mem_nhds γ N)
  -- good indices: agreement on a window, and the window lies inside the walk
  have hgood : ∀ N J : ℕ, ∃ j, (∀ n : ℤ, -(N : ℤ) ≤ n → n ≤ N → q j n = γ n) ∧ N ≤ a j ∧
      a j + N ≤ (ps j).length ∧ zs j ∈ terminalTail {u} (J + 1) := by
    intro N J
    obtain ⟨j, hj1, hj2⟩ :=
      ((hagree N).and_eventually (eventually_ge_atTop (2 * (N + R + J) + 3))).exists
    have hv := hR (vs j) (hvS j)
    have hfar := avoidanceBigeodesic_far (ps j) (ha2 j) (R := R) (j := j)
      (by rw [ha1 j]; exact hv.1) (by rw [ha1 j]; exact hv.2) (hxs j) (hzs j)
    refine ⟨j, hj1, by omega, by omega, ?_⟩
    exact avoidanceBigeodesic_mem_tail (by omega) (hzs j) (hzu j)
  -- adjacency
  have hadj : ∀ n : ℤ, grid.Adj (γ n) (γ (n + 1)) := by
    intro n
    obtain ⟨j, hj1, hj2, hj3, -⟩ := hgood (n.natAbs + 1) 0
    rw [← hj1 n (by omega) (by omega), ← hj1 (n + 1) (by omega) (by omega), hq, hq]
    have : ((a j : ℤ) + (n + 1)).toNat = ((a j : ℤ) + n).toNat + 1 := by omega
    rw [this]
    exact (ps j).adj_getVert_succ (by omega)
  -- passage times along `γ`
  have hsum : ∀ (n : ℤ) (m : ℕ), (passageTime ω (γ n) (γ (n + m)) : ℝ) =
      ∑ k ∈ Finset.range m, R418.Exist.wt ω (γ (n + k)) (γ (n + k + 1)) := by
    intro n m
    obtain ⟨j, hj1, hj2, hj3, -⟩ := hgood (n.natAbs + m + 1) 0
    have hqs : ∀ (k : ℕ) (t : ℤ), k ≤ m + 1 → t = n + k →
        γ t = (ps j).getVert (((a j : ℤ) + n).toNat + k) := by
      intro k t hk ht
      rw [← hj1 t (by omega) (by omega), hq]
      congr 1
      omega
    have hw := avoidanceBigeodesic_passageTime_window (hps j) (s := ((a j : ℤ) + n).toNat) (m := m)
      (by omega)
    have e0 : γ n = (ps j).getVert (((a j : ℤ) + n).toNat) := by
      simpa using hqs 0 n (by omega) (by simp)
    rw [e0, hqs m (n + m) (by omega) rfl, hw]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.1 hk
    rw [hqs k (n + k) (by omega) rfl, hqs (k + 1) (n + k + 1) (by omega) (by push_cast; ring),
      add_assoc]
  have hbig : IsBigeodesic ω γ := by
    intro i
    refine R418.Trap.isRay_of_sums (fun k => ?_) (fun m => ?_)
    · have e : i + ((k + 1 : ℕ) : ℤ) = i + k + 1 := by push_cast; ring
      show grid.Adj (γ (i + (k : ℤ))) (γ (i + ((k + 1 : ℕ) : ℤ)))
      rw [e]
      exact hadj (i + k)
    · show (passageTime ω (γ (i + ((0 : ℕ) : ℤ))) (γ (i + (m : ℤ))) : ℝ) =
        ∑ k ∈ Finset.range m, R418.Exist.wt ω (γ (i + (k : ℤ))) (γ (i + ((k + 1 : ℕ) : ℤ)))
      rw [Nat.cast_zero, add_zero, hsum i m]
      refine Finset.sum_congr rfl fun k _ => ?_
      have e : i + ((k + 1 : ℕ) : ℤ) = i + k + 1 := by push_cast; ring
      rw [e]
  have h0S : γ 0 ∈ S := by
    obtain ⟨j, hj1, -⟩ := hgood 0 0
    rw [← hj1 0 (by omega) (by omega), hq]
    simpa [ha1 j] using hvS j
  refine ⟨γ, hbig, h0S, fun i => ?_⟩
  rw [mem_prefixLimitSet_iff]
  intro m J
  obtain ⟨j, hj1, hj2, hj3, hj4⟩ := hgood (i + m + 1) J
  have hstart : (ps j).getVert (a j - i) = γ (-(i : ℤ)) := by
    rw [← hj1 (-(i : ℤ)) (by omega) (by omega), hq]
    congr 1
    omega
  refine ⟨zs j, hj4, ((ps j).drop (a j - i)).copy hstart rfl,
    avoidanceBigeodesic_isGeodesic_copy (R418.Trap.isGeodesic_drop (hps j) _) hstart, ?_,
    fun t ht => ?_⟩
  · simp only [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.drop_length]
    omega
  · simp only [SimpleGraph.Walk.getVert_copy, SimpleGraph.Walk.drop_getVert]
    rw [← hj1 ((t : ℤ) - i) (by omega) (by omega), hq]
    congr 1
    omega

end AhlbergHoffman.A2.Prescribed
