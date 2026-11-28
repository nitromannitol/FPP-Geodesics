/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R413.Travel.Lemma3
public import AhlbergHoffman.R413.Local.Trim

/-!
# All usable endpoints

* `NetOK F M θ₀`: the network threshold `M` and the Peierls parameter `θ₀` satisfy the bound
  `4 F(M, ∞) ≤ θ₀^{18}` in the form used by `measure_not_smallAt_le` and `measure_lemma2_fail_le`;
  `exists_netOK`;
* `measure_not_l2Good_le`: the connection lemma fails on a square of side `v` (with `K = 8 v + 4`) with
  probability at most `2^{-4v}`;
* `lemma4`: for fixed `D, η, δ`, with probability tending to one,
  uniformly in deterministic sets `V` of diameter at most `D s`, every two usable vertices of `V`
  are joined by a walk of cost at most `μ(q - p) + η s` within distance `δ s` of `[p, q]`.

Proof: a net of mesh `g ≈ γ s` around a point of `V`; every net point `z` reaches a
vertex `g(z)` of `𝒞` by a horizontal run of at most `2 h₁` steps (`exists_exit`, with a fixed
`h₁`), of finite cost; the connection lemma joins `p` to `g(z)` inside the square of side `2g` at `z`; local
near-optimal travel joins net points. The replacement of `𝒞` by `U_h` is made
where it is used, via the equivalence of `𝒞` and the local test under small holes.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology SimpleGraph
open scoped NNReal ENNReal

namespace AhlbergHoffman.R413

open AhlbergHoffman.Planar AhlbergHoffman.Bridge AhlbergHoffman.Convex

theorem walkCost_reverse (ω : Config) {u v : ℤ × ℤ} (p : grid.Walk u v) :
    walkCost ω p.reverse = walkCost ω p := by
  simp only [walkCost, Walk.darts_reverse, List.map_reverse, List.sum_reverse, List.map_map]
  congr 1
  refine List.map_congr_left fun d _ => ?_
  simp only [Function.comp_apply]
  congr 1
  exact Subtype.ext (Dart.edge_symm d)

/-! ### Network parameters -/

/-- The bound `θ₀ ≤ 2^{-7}` and `4 F(M, ∞) ≤ θ₀^{18}` in the form used below. -/
structure NetOK (F : Measure ℝ≥0) (M : ℝ≥0) (θ₀ : ℝ≥0∞) : Prop where
  le : θ₀ ≤ (2⁻¹ : ℝ≥0∞) ^ 7
  tail : 4 * F (Ioi M) ≤ (θ₀ ^ 2) ^ 9

theorem exists_netOK (F : Measure ℝ≥0) [IsProbabilityMeasure F] :
    ∃ M : ℝ≥0, NetOK F M ((2⁻¹ : ℝ≥0∞) ^ 7) := by
  have h := tendsto_measure_iInter_atTop (μ := F) (s := fun M : ℝ≥0 => Ioi M)
    (fun _ => measurableSet_Ioi.nullMeasurableSet) (fun M M' h x hx => lt_of_le_of_lt h hx)
    ⟨0, measure_ne_top _ _⟩
  have hempty : (⋂ M : ℝ≥0, Ioi M) = ∅ := by
    ext x; simp only [mem_iInter, mem_Ioi, mem_empty_iff_false, iff_false, not_forall, not_lt]
    exact ⟨x, le_rfl⟩
  rw [hempty, measure_empty] at h
  have hpos : (0 : ℝ≥0∞) < ((((2⁻¹ : ℝ≥0∞) ^ 7) ^ 2) ^ 9) / 4 :=
    ENNReal.div_pos (by simp) (by norm_num)
  obtain ⟨M, hM⟩ := (h.eventually (Iic_mem_nhds hpos)).exists
  refine ⟨M, le_rfl, ?_⟩
  calc 4 * F (Ioi M) ≤ 4 * (((((2⁻¹ : ℝ≥0∞) ^ 7) ^ 2) ^ 9) / 4) := by gcongr; exact hM
    _ = _ := ENNReal.mul_div_cancel (by norm_num) (by norm_num)

variable {P : Measure Config} {F : Measure ℝ≥0} [IsProbabilityMeasure F] {M : ℝ≥0}
  {θ₀ : ℝ≥0∞}

theorem NetOK.smallAt (hN : NetOK F M θ₀) (hP : IsIIDWeights P F) (h : ℕ) (v : ℤ × ℤ) :
    P {ω : Config | ¬ SmallAt (badSet M ω) h v} ≤ 16 * (1 / 2) ^ h := by
  refine measure_not_smallAt_le hP (θ := θ₀ ^ 2) ?_ hN.tail h v
  have h1 : θ₀ ^ 2 ≤ ((2⁻¹ : ℝ≥0∞) ^ 7) ^ 2 := pow_le_pow_left₀ zero_le hN.le 2
  have h2 : (64 : ℝ≥0∞) * ((2⁻¹ : ℝ≥0∞) ^ 7) ^ 2 ≤ 1 / 8 := by
    have e1 : ((2⁻¹ : ℝ≥0∞) ^ 7) ^ 2 = (2⁻¹) ^ 6 * ((2⁻¹) ^ 3 * (2⁻¹) ^ 5) := by
      rw [← pow_mul, ← pow_add, ← pow_add]
    have e2 : (64 : ℝ≥0∞) * (2⁻¹) ^ 6 = 1 := by
      rw [show (64 : ℝ≥0∞) = 2 ^ 6 by norm_num, ← mul_pow,
        ENNReal.mul_inv_cancel (by simp) (by simp), one_pow]
    have e3 : (1 / 8 : ℝ≥0∞) = (2⁻¹) ^ 3 := by
      rw [← ENNReal.inv_pow, one_div]; norm_num
    rw [e1, ← mul_assoc, e2, one_mul, e3]
    calc (2⁻¹ : ℝ≥0∞) ^ 3 * (2⁻¹) ^ 5 ≤ (2⁻¹) ^ 3 * 1 := by
          gcongr; exact pow_le_one₀ zero_le (by norm_num)
      _ = _ := mul_one _
  calc 64 * θ₀ ^ 2 ≤ 64 * ((2⁻¹ : ℝ≥0∞) ^ 7) ^ 2 := by gcongr
    _ ≤ 1 / 8 := h2

/-- The failure event of the connection lemma on the square `a + [0, v]²`, with size bound `K`. -/
def L2Good (M : ℝ≥0) (ω : Config) (a : ℤ × ℤ) (v K : ℕ) : Prop :=
  ∀ p q, p ∈ sqBox a v → q ∈ sqBox a v →
    (∀ x ∈ (lWalk p q).support, x ∈ badSet M ω → (starComp (badSet M ω) x).Finite) ∧
      (compsOf (badSet M ω) (lWalk p q).support).ncard < K

theorem tsum_geom_tail_le (K : ℕ) :
    ∑' m : ℕ, 8 * ((2⁻¹ : ℝ≥0∞)) ^ (K + m) = 16 * (2⁻¹ : ℝ≥0∞) ^ K := by
  simp_rw [pow_add, ← mul_assoc]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two, mul_assoc, mul_comm _ (2 : ℝ≥0∞),
    ← mul_assoc]
  norm_num

/-- **Lemma 2 on one square**: failure probability at most `2^{-4v}` with `K = 8v + 4`. -/
theorem measure_not_l2Good_le (hN : NetOK F M θ₀) (hP : IsIIDWeights P F) (a : ℤ × ℤ) (v : ℕ) :
    P {ω : Config | ¬ L2Good M ω a v (8 * v + 4)} ≤ (2⁻¹ : ℝ≥0∞) ^ (4 * v) := by
  have hθ1 : θ₀ ≤ 1 := hN.le.trans (pow_le_one₀ zero_le (by norm_num))
  refine (measure_lemma2_fail_le hP hθ1 hN.tail a v (by omega)).trans ?_
  have h64 : 64 * θ₀ ≤ 2⁻¹ := by
    calc 64 * θ₀ ≤ 64 * (2⁻¹ : ℝ≥0∞) ^ 7 := by gcongr; exact hN.le
      _ = 2⁻¹ := by
          rw [show (64 : ℝ≥0∞) = 2 ^ 6 by norm_num, show 7 = 6 + 1 by norm_num, pow_add,
            ← mul_assoc, ← mul_pow, ENNReal.mul_inv_cancel (by simp) (by simp),
            one_pow, one_mul, pow_one]
  have hsum : ∑' m : ℕ, 8 * (64 * θ₀) ^ (8 * v + 4 + m) ≤ 16 * (2⁻¹ : ℝ≥0∞) ^ (8 * v + 4) := by
    rw [← tsum_geom_tail_le]
    exact ENNReal.tsum_le_tsum fun m => by gcongr
  have hv : ((v : ℝ≥0∞) + 1) ≤ 2 ^ v := by
    have : v + 1 ≤ 2 ^ v := Nat.lt_two_pow_self
    exact_mod_cast this
  calc ((((v : ℝ≥0∞) + 1) ^ 2) ^ 2) * ∑' m : ℕ, 8 * (64 * θ₀) ^ (8 * v + 4 + m)
      ≤ (((2 : ℝ≥0∞) ^ v) ^ 2) ^ 2 * (16 * (2⁻¹ : ℝ≥0∞) ^ (8 * v + 4)) := by
        gcongr
    _ = (2⁻¹ : ℝ≥0∞) ^ (4 * v) := by
        have h2 : (2 : ℝ≥0∞) * 2⁻¹ = 1 := ENNReal.mul_inv_cancel (by simp) (by simp)
        rw [show (16 : ℝ≥0∞) = 2 ^ 4 by norm_num]
        calc (((2 : ℝ≥0∞) ^ v) ^ 2) ^ 2 * (2 ^ 4 * (2⁻¹ : ℝ≥0∞) ^ (8 * v + 4))
            = ((2 : ℝ≥0∞) * 2⁻¹) ^ (4 * v + 4) * (2⁻¹ : ℝ≥0∞) ^ (4 * v) := by ring
          _ = _ := by rw [h2, one_pow, one_mul]

/-! ### The deterministic part of Lemma 4 -/

theorem norm_toPlane_le_of_abs {x : ℤ × ℤ} {c : ℝ} (h1 : |(x.1 : ℝ)| ≤ c) (h2 : |(x.2 : ℝ)| ≤ c) :
    ‖toPlane x‖ ≤ 2 * c := by
  refine (norm_le_abs_add_abs _).trans ?_
  simp only [toPlane]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  linarith

theorem norm_toPlane_sub_le {x y : ℤ × ℤ} {c : ℤ} (h1 : |x.1 - y.1| ≤ c) (h2 : |x.2 - y.2| ≤ c) :
    ‖toPlane x - toPlane y‖ ≤ 2 * c := by
  rw [← toPlane_sub]
  refine norm_toPlane_le_of_abs ?_ ?_
  · rw [Prod.fst_sub, ← Int.cast_abs]; exact_mod_cast h1
  · rw [Prod.snd_sub, ← Int.cast_abs]; exact_mod_cast h2

/-- Moving the endpoints of a segment moves distances to it by at most the larger displacement. -/
theorem infDist_segment_le (x a b a' b' : Plane) :
    Metric.infDist x (segment ℝ a' b') ≤
      Metric.infDist x (segment ℝ a b) + max ‖a - a'‖ ‖b - b'‖ := by
  have hne : (segment ℝ a b).Nonempty := ⟨a, left_mem_segment ℝ a b⟩
  have : Metric.infDist x (segment ℝ a' b') - max ‖a - a'‖ ‖b - b'‖ ≤
      Metric.infDist x (segment ℝ a b) := by
    refine (Metric.le_infDist hne).2 fun y hy => ?_
    obtain ⟨c, d, hc, hd, hcd, rfl⟩ := hy
    have hy' : c • a' + d • b' ∈ segment ℝ a' b' := ⟨c, d, hc, hd, hcd, rfl⟩
    have h1 := Metric.infDist_le_dist_of_mem (x := x) hy'
    have h2 : dist (c • a + d • b) (c • a' + d • b') ≤ max ‖a - a'‖ ‖b - b'‖ := by
      rw [dist_eq_norm]
      have e : c • a + d • b - (c • a' + d • b') = c • (a - a') + d • (b - b') := by
        simp only [smul_sub]; abel
      rw [e]
      calc ‖c • (a - a') + d • (b - b')‖ ≤ c * ‖a - a'‖ + d * ‖b - b'‖ := by
            refine (norm_add_le _ _).trans ?_
            rw [norm_smul, norm_smul, Real.norm_of_nonneg hc, Real.norm_of_nonneg hd]
        _ ≤ c * max ‖a - a'‖ ‖b - b'‖ + d * max ‖a - a'‖ ‖b - b'‖ := by
            gcongr
            · exact le_max_left _ _
            · exact le_max_right _ _
        _ = _ := by rw [← add_mul, hcd, one_mul]
    have h3 := dist_triangle x (c • a + d • b) (c • a' + d • b')
    linarith
  linarith

/-- The horizontal walk from `z` to `z + (t, 0)`. -/
def hWalkSeq (z : ℤ × ℤ) (t : ℕ) : grid.Walk z (z + ((t : ℤ), 0)) :=
  (walkOfSeq (hseq z) t fun k _ => isLPath_hseq z t k (by omega)).copy (by simp [hseq])
    (by simp [hseq])

theorem walkCost_hWalkSeq (ω : Config) (z : ℤ × ℤ) (t : ℕ) :
    (walkCost ω (hWalkSeq z t) : ℝ) = segCost ω (hseq z) 0 t := by
  rw [hWalkSeq, AhlbergHoffman.Glue.walkCost_copy, walkCost_walkOfSeq]

theorem mem_support_hWalkSeq {z x : ℤ × ℤ} {t : ℕ} (hx : x ∈ (hWalkSeq z t).support) :
    ∃ k ≤ t, x = z + ((k : ℤ), 0) := by
  rw [hWalkSeq, Walk.support_copy, support_walkOfSeq, List.mem_map] at hx
  obtain ⟨k, hk, rfl⟩ := hx
  exact ⟨k, by rw [List.mem_range] at hk; omega, rfl⟩

theorem mem_sqBox_iff {a x : ℤ × ℤ} {v : ℕ} :
    x ∈ sqBox a v ↔ a.1 ≤ x.1 ∧ x.1 ≤ a.1 + v ∧ a.2 ≤ x.2 ∧ x.2 ≤ a.2 + v := Iff.rfl

variable {μ : PlaneNorm}

/-- **One side of Lemma 4**: a usable vertex `p` in the net square of `z` is joined to `z` by a
walk of cost at most `M (36 g + 32) + c₁`, within sup distance `18 g + 5` of `p`. -/
theorem exists_attach {ω : Config} {z p : ℤ × ℤ} {g h₁ : ℕ} (hg : h₁ ≤ g)
    (hp : p ∈ sqBox z g) (hpC : p ∈ usableSet (badSet M ω))
    (hsm : SmallAt (badSet M ω) h₁ z) (hL2 : L2Good M ω z (2 * g) (8 * (2 * g) + 4)) :
    ∃ w : grid.Walk p z, (walkCost ω w : ℝ) ≤ M * (132 * g + 32) +
        segCost ω (hseq z) 0 (2 * h₁) ∧
      ∀ x ∈ w.support, |x.1 - p.1| ≤ 18 * g + 5 ∧ |x.2 - p.2| ≤ 18 * g + 5 := by
  obtain ⟨t, ht, htC⟩ := exists_exit (Bd := badSet M ω) (e := (1, 0))
    (by rw [adj_iff_coord]; simp) hsm
  have hte : z + (t : ℤ) • ((1, 0) : ℤ × ℤ) = z + ((t : ℤ), 0) := by simp
  rw [hte] at htC
  have hp2 : p ∈ sqBox z (2 * g) := by
    rw [mem_sqBox_iff] at hp ⊢; push_cast; omega
  have ht2 : z + ((t : ℤ), 0) ∈ sqBox z (2 * g) := by
    rw [mem_sqBox_iff]; simp only [Prod.fst_add, Prod.snd_add]; push_cast; omega
  obtain ⟨w₁, hw₁c, hw₁s⟩ := lemma2_det hL2 hp2 ht2 hpC htC
  refine ⟨w₁.append (hWalkSeq z t).reverse, ?_, fun x hx => ?_⟩
  · rw [AhlbergHoffman.Glue.walkCost_append, NNReal.coe_add, walkCost_reverse,
      walkCost_hWalkSeq]
    have hmono : segCost ω (hseq z) 0 t ≤ segCost ω (hseq z) 0 (2 * h₁) :=
      segCost_mono le_rfl ht
    have : (M : ℝ) * (2 * ((2 * g : ℕ) : ℝ) + 8 * ((8 * (2 * g) + 4 : ℕ) : ℝ)) =
        M * (132 * g + 32) := by push_cast; ring
    linarith
  · rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hx
    rw [mem_sqBox_iff] at hp
    rcases hx with hx | hx
    · obtain ⟨a1, a2, a3, a4⟩ := hw₁s x hx
      push_cast at a1 a2 a3 a4
      constructor <;> rw [abs_le] <;> constructor <;> omega
    · obtain ⟨k, hk, rfl⟩ := mem_support_hWalkSeq hx
      simp only [Prod.fst_add, Prod.snd_add]
      constructor <;> rw [abs_le] <;> constructor <;> omega

/-- **Deterministic part of Lemma 4.** -/
theorem lemma4_det {ω : Config} {p q z z' : ℤ × ℤ} {g h₁ : ℕ} {β c₃ ρ : ℝ}
    (hβ : ∀ x, μ.1 x ≤ β * ‖x‖) (hg : h₁ ≤ g) (hg1 : 1 ≤ g)
    (hp : p ∈ sqBox z g) (hq : q ∈ sqBox z' g)
    (hpC : p ∈ usableSet (badSet M ω)) (hqC : q ∈ usableSet (badSet M ω))
    (hsm : SmallAt (badSet M ω) h₁ z) (hsm' : SmallAt (badSet M ω) h₁ z')
    (hL2 : L2Good M ω z (2 * g) (8 * (2 * g) + 4))
    (hL2' : L2Good M ω z' (2 * g) (8 * (2 * g) + 4))
    (h3 : ω ∈ tubeEvent μ c₃ ρ z z') :
    ω ∈ tubeEvent μ (c₃ + 2 * (M * (132 * g + 32)) + segCost ω (hseq z) 0 (2 * h₁) +
      segCost ω (hseq z') 0 (2 * h₁) + β * (4 * g)) (ρ + 46 * g) p q := by
  have hβ0 : 0 ≤ β := by
    have := hβ (toPlane (1, 0))
    have h1 : ‖toPlane ((1, 0) : ℤ × ℤ)‖ = 1 := by
      simp [toPlane, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    rw [h1, mul_one] at this
    exact (apply_nonneg _ _).trans this
  obtain ⟨w₁, hw₁c, hw₁s⟩ := exists_attach hg hp hpC hsm hL2
  obtain ⟨w₅, hw₅c, hw₅s⟩ := exists_attach hg hq hqC hsm' hL2'
  obtain ⟨w₃, hw₃c, hw₃s⟩ := h3
  rw [mem_sqBox_iff] at hp hq
  have hzp : ‖toPlane z - toPlane p‖ ≤ 2 * g := by
    have := norm_toPlane_sub_le (x := z) (y := p) (c := g)
      (by rw [abs_le]; constructor <;> omega) (by rw [abs_le]; constructor <;> omega)
    exact_mod_cast this
  have hzq : ‖toPlane z' - toPlane q‖ ≤ 2 * g := by
    have := norm_toPlane_sub_le (x := z') (y := q) (c := g)
      (by rw [abs_le]; constructor <;> omega) (by rw [abs_le]; constructor <;> omega)
    exact_mod_cast this
  refine ⟨(w₁.append w₃).append w₅.reverse, ?_, fun x hx => ?_⟩
  · rw [AhlbergHoffman.Glue.walkCost_append, AhlbergHoffman.Glue.walkCost_append,
      walkCost_reverse, NNReal.coe_add, NNReal.coe_add]
    have hμ : μ.1 (toPlane z' - toPlane z) ≤ μ.1 (toPlane q - toPlane p) + β * (4 * g) := by
      have e : toPlane z' - toPlane z =
          (toPlane q - toPlane p) + (toPlane z' - toPlane q) + (toPlane p - toPlane z) := by abel
      rw [e]
      have a1 := map_add_le_add μ.1 ((toPlane q - toPlane p) + (toPlane z' - toPlane q))
        (toPlane p - toPlane z)
      have a2 := map_add_le_add μ.1 (toPlane q - toPlane p) (toPlane z' - toPlane q)
      have a3 := hβ (toPlane z' - toPlane q)
      have a4 := hβ (toPlane p - toPlane z)
      rw [norm_sub_rev] at a4
      nlinarith
    linarith
  · rw [Walk.mem_support_append_iff, Walk.mem_support_append_iff, Walk.support_reverse,
      List.mem_reverse] at hx
    have hg0 : (0 : ℝ) ≤ g := by positivity
    have hg1' : (1 : ℝ) ≤ g := by exact_mod_cast hg1
    rcases hx with (hx | hx) | hx
    · obtain ⟨a1, a2⟩ := hw₁s x hx
      have := norm_toPlane_sub_le a1 a2
      refine (Metric.infDist_le_dist_of_mem (left_mem_segment ℝ _ _)).trans ?_
      rw [dist_eq_norm]
      have hρ : 0 ≤ ρ := (Metric.infDist_nonneg).trans (hw₃s _ (w₃.start_mem_support))
      push_cast at this
      linarith
    · refine (infDist_segment_le _ (toPlane z) (toPlane z') _ _).trans ?_
      have := hw₃s x hx
      have hmax : max ‖toPlane z - toPlane p‖ ‖toPlane z' - toPlane q‖ ≤ 2 * g :=
        max_le hzp hzq
      linarith
    · obtain ⟨a1, a2⟩ := hw₅s x hx
      have := norm_toPlane_sub_le a1 a2
      refine (Metric.infDist_le_dist_of_mem (right_mem_segment ℝ _ _)).trans ?_
      rw [dist_eq_norm]
      have hρ : 0 ≤ ρ := (Metric.infDist_nonneg).trans (hw₃s _ (w₃.start_mem_support))
      push_cast at this
      linarith

theorem tubeEvent_mono {c c' ρ ρ' : ℝ} (hc : c ≤ c') (hρ : ρ ≤ ρ') (p q : ℤ × ℤ) :
    tubeEvent μ c ρ p q ⊆ tubeEvent μ c' ρ' p q := by
  rintro ω ⟨w, hw1, hw2⟩
  exact ⟨w, hw1.trans (by linarith), fun x hx => (hw2 x hx).trans hρ⟩

theorem exists_pow_half_le {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ h : ℕ, ∀ n ≥ h, (2⁻¹ : ℝ≥0∞) ^ n ≤ ε := by
  have := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := 2⁻¹) (by norm_num)
  exact eventually_atTop.1 (this.eventually (Iic_mem_nhds hε))

/-- Coordinates of a lattice point are bounded by its Euclidean norm. -/
theorem abs_sub_le_norm (p q : ℤ × ℤ) :
    |((p.1 - q.1 : ℤ) : ℝ)| ≤ ‖toPlane p - toPlane q‖ ∧
      |((p.2 - q.2 : ℤ) : ℝ)| ≤ ‖toPlane p - toPlane q‖ := by
  rw [← toPlane_sub]
  exact toPlane_apply_le_norm (p - q)

/-- The net square containing `p`: `p ∈ sqBox (p₀ + g a) g` with `a = ⌊(p - p₀)/g⌋`. -/
theorem mem_sqBox_net (p₀ p : ℤ × ℤ) {g : ℕ} (hg : 0 < g) :
    p ∈ sqBox (p₀ + ((g : ℤ) * ((p.1 - p₀.1) / g), (g : ℤ) * ((p.2 - p₀.2) / g))) g := by
  have hg' : (0 : ℤ) < g := by exact_mod_cast hg
  have e1 := Int.emod_add_ediv_mul (p.1 - p₀.1) g
  have e2 := Int.emod_add_ediv_mul (p.2 - p₀.2) g
  have a1 := Int.emod_nonneg (p.1 - p₀.1) hg'.ne'
  have a2 := Int.emod_lt_of_pos (p.1 - p₀.1) hg'
  have a3 := Int.emod_nonneg (p.2 - p₀.2) hg'.ne'
  have a4 := Int.emod_lt_of_pos (p.2 - p₀.2) hg'
  rw [mem_sqBox_iff]
  simp only [Prod.fst_add, Prod.snd_add]
  rw [mul_comm (g : ℤ) ((p.1 - p₀.1) / g), mul_comm (g : ℤ) ((p.2 - p₀.2) / g)]
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem abs_ediv_le {x : ℤ} {g N : ℕ} (hg : 0 < g) (hx : |x| ≤ (N : ℤ) * g) :
    |x / (g : ℤ)| ≤ N + 1 := by
  have hg' : (0 : ℤ) < g := by exact_mod_cast hg
  rw [abs_le] at hx ⊢
  constructor
  · rw [Int.le_ediv_iff_mul_le hg']
    nlinarith
  · have : x / g < (N + 1 : ℤ) := by
      rw [Int.ediv_lt_iff_lt_mul hg']
      nlinarith
    omega

variable [IsProbabilityMeasure P]

/-- **All usable endpoints.** -/
theorem lemma4 (hP : IsIIDWeights P F) (hμ : IsShapeNorm P μ) (hN : NetOK F M θ₀) {D η δ : ℝ}
    (hη : 0 < η) (hδ : 0 < δ) {τ : ℝ≥0∞} (hτ : 0 < τ) :
    ∃ s₀ : ℝ, ∀ s ≥ s₀, ∀ V : Set (ℤ × ℤ),
      (∀ p ∈ V, ∀ q ∈ V, ‖toPlane q - toPlane p‖ ≤ D * s) →
      P {ω | ∃ p ∈ V, ∃ q ∈ V, p ∈ usableSet (badSet M ω) ∧ q ∈ usableSet (badSet M ω) ∧
        ω ∉ tubeEvent μ (η * s) (δ * s) p q} ≤ τ := by
  classical
  obtain ⟨β, hβ0, hβ⟩ := exists_le_mul_norm μ.1
  set γ : ℝ := min (δ / 200) (η / (2000 * (M + β + 1))) with hγ
  have hM0 : (0 : ℝ) ≤ M := M.2
  have hγpos : 0 < γ := lt_min (by positivity) (by positivity)
  have hγδ : γ ≤ δ / 200 := min_le_left _ _
  have hγη : γ * (2000 * (M + β + 1)) ≤ η := by
    have := min_le_right (δ / 200) (η / (2000 * (M + β + 1)))
    rw [← hγ, le_div_iff₀ (by positivity)] at this
    exact this
  set N'' : ℕ := ⌈D / γ⌉₊ with hN''
  set N' : ℕ := N'' + 1 with hN'
  set Kn : ℕ := (2 * N' + 1) ^ 2 with hKn
  have hKn0 : (Kn : ℝ≥0∞) ≠ 0 := by simp [hKn]
  have hKnt : (Kn : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  set q := τ / 2 / 2 with hq
  have hqpos : 0 < q := ENNReal.div_pos (ENNReal.div_pos hτ.ne' (by simp)).ne' (by simp)
  set ε₁ := q / Kn with hε₁
  have hε₁pos : 0 < ε₁ := ENNReal.div_pos hqpos.ne' hKnt
  set ε₂ := q / Kn / Kn with hε₂
  have hε₂pos : 0 < ε₂ := ENNReal.div_pos (ENNReal.div_pos hqpos.ne' hKnt).ne' hKnt
  -- the hole size `h₁` at net points
  obtain ⟨h₁, hh₁⟩ : ∃ h : ℕ, 16 * (1 / 2 : ℝ≥0∞) ^ h ≤ ε₁ := by
    have := ENNReal.Tendsto.const_mul (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
      (r := 1 / 2) (by norm_num)) (Or.inr (show (16 : ℝ≥0∞) ≠ ∞ by norm_num))
    rw [mul_zero] at this
    exact (this.eventually (Iic_mem_nhds hε₁pos)).exists
  -- the horizontal runs
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.1 ((tendsto_measure_segCost_hseq hP (2 * h₁)).eventually
    (Iic_mem_nhds hε₁pos))
  -- Lemma 2 on the net squares
  obtain ⟨G₀, hG₀⟩ := exists_pow_half_le hε₁pos
  -- Lemma 3 between net points
  obtain ⟨s₃, hs₃⟩ := lemma3 hP hμ (D := 8 * N' * γ) (η := η / 4) (δ := δ / 2) (by positivity)
    (by positivity) (by positivity) hε₂pos
  refine ⟨max (max s₃ (1 / γ)) (max ((h₁ + G₀ + 1) / γ) (16 * x₀ / η)), fun s hs V hV => ?_⟩
  have hs₃' : s₃ ≤ s := (le_max_left _ _).trans ((le_max_left _ _).trans hs)
  have hsγ : 1 / γ ≤ s := (le_max_right _ _).trans ((le_max_left _ _).trans hs)
  have hsh : (h₁ + G₀ + 1) / γ ≤ s := (le_max_left _ _).trans ((le_max_right _ _).trans hs)
  have hsx : 16 * x₀ / η ≤ s := (le_max_right _ _).trans ((le_max_right _ _).trans hs)
  have hγs : 1 ≤ γ * s := by rw [div_le_iff₀ hγpos] at hsγ; linarith
  have hspos : 0 < s := by nlinarith
  have hγs' : (h₁ + G₀ + 1 : ℝ) ≤ γ * s := by rw [div_le_iff₀ hγpos] at hsh; linarith
  set g : ℕ := ⌈γ * s⌉₊ with hg
  have hg1 : γ * s ≤ g := Nat.le_ceil _
  have hg2 : (g : ℝ) < γ * s + 1 := Nat.ceil_lt_add_one (by positivity)
  have hgpos : 0 < g := by exact_mod_cast (show (0 : ℝ) < g by linarith)
  have hgh : h₁ ≤ g := by exact_mod_cast (show (h₁ : ℝ) ≤ g by linarith)
  have hgG : G₀ ≤ g := by exact_mod_cast (show (G₀ : ℝ) ≤ g by linarith)
  have hg2γ : (g : ℝ) ≤ 2 * γ * s := by linarith
  -- the empty case
  rcases V.eq_empty_or_nonempty with hVe | ⟨p₀, hp₀⟩
  · simp [hVe]
  -- the net
  set I : Finset (ℤ × ℤ) := Finset.Icc (-(N' : ℤ), -(N' : ℤ)) ((N' : ℤ), (N' : ℤ)) with hI
  have hIcard : I.card = Kn := by
    rw [hI, Finset.Icc_prod_def, Finset.card_product, Int.card_Icc, hKn]
    have : ((N' : ℤ) + 1 - -(N' : ℤ)).toNat = 2 * N' + 1 := by omega
    rw [this, sq]
  set z : ℤ × ℤ → ℤ × ℤ := fun a => p₀ + ((g : ℤ) * a.1, (g : ℤ) * a.2) with hz
  set B₁ : ℤ × ℤ → Set Config := fun a => {ω | ¬ SmallAt (badSet M ω) h₁ (z a)}
  set B₂ : ℤ × ℤ → Set Config := fun a => {ω | η * s / 16 < segCost ω (hseq (z a)) 0 (2 * h₁)}
  set B₃ : ℤ × ℤ → Set Config := fun a => {ω | ¬ L2Good M ω (z a) (2 * g) (8 * (2 * g) + 4)}
  set B₄ : ℤ × ℤ → ℤ × ℤ → Set Config :=
    fun a a' => (tubeEvent μ (η / 4 * s) (δ / 2 * s) (z a) (z a'))ᶜ
  have hsub : {ω | ∃ p ∈ V, ∃ q ∈ V, p ∈ usableSet (badSet M ω) ∧
      q ∈ usableSet (badSet M ω) ∧ ω ∉ tubeEvent μ (η * s) (δ * s) p q} ⊆
      (⋃ a ∈ I, (B₁ a ∪ B₂ a ∪ B₃ a)) ∪ ⋃ a ∈ I, ⋃ a' ∈ I, B₄ a a' := by
    rintro ω ⟨p, hp, q', hq', hpC, hqC, hnot⟩
    -- the net squares of `p` and `q'`
    have hidx : ∀ x ∈ V, ((x.1 - p₀.1) / (g : ℤ), (x.2 - p₀.2) / (g : ℤ)) ∈ I := by
      intro x hx
      obtain ⟨a1, a2⟩ := abs_sub_le_norm x p₀
      have hd := hV p₀ hp₀ x hx
      have hN1 : D / γ ≤ N'' := Nat.le_ceil _
      have hDg : D * s ≤ (N'' : ℝ) * g := by
        calc D * s = D / γ * (γ * s) := by field_simp
          _ ≤ N'' * g := by gcongr
      have b1 : |x.1 - p₀.1| ≤ (N'' : ℤ) * g := by
        have h' : ((|x.1 - p₀.1| : ℤ) : ℝ) ≤ (((N'' * g : ℕ) : ℤ) : ℝ) := by
          rw [Int.cast_abs]; push_cast; push_cast at a1; linarith
        have h'' := Int.cast_le.1 h'
        push_cast at h''
        exact h''
      have b2 : |x.2 - p₀.2| ≤ (N'' : ℤ) * g := by
        have h' : ((|x.2 - p₀.2| : ℤ) : ℝ) ≤ (((N'' * g : ℕ) : ℤ) : ℝ) := by
          rw [Int.cast_abs]; push_cast; push_cast at a2; linarith
        have h'' := Int.cast_le.1 h'
        push_cast at h''
        exact h''
      have c1 := abs_ediv_le hgpos b1
      have c2 := abs_ediv_le hgpos b2
      rw [abs_le] at c1 c2
      rw [hI, Finset.mem_Icc]
      exact ⟨⟨c1.1, c2.1⟩, ⟨c1.2, c2.2⟩⟩
    set a := ((p.1 - p₀.1) / (g : ℤ), (p.2 - p₀.2) / (g : ℤ)) with ha
    set a' := ((q'.1 - p₀.1) / (g : ℤ), (q'.2 - p₀.2) / (g : ℤ)) with ha'
    have haI := hidx p hp
    have ha'I := hidx q' hq'
    by_cases hb1 : ω ∈ B₁ a ∪ B₂ a ∪ B₃ a
    · exact Or.inl (mem_iUnion₂.2 ⟨a, haI, hb1⟩)
    by_cases hb1' : ω ∈ B₁ a' ∪ B₂ a' ∪ B₃ a'
    · exact Or.inl (mem_iUnion₂.2 ⟨a', ha'I, hb1'⟩)
    by_cases hb4 : ω ∈ B₄ a a'
    · exact Or.inr (mem_iUnion₂.2 ⟨a, haI, mem_iUnion₂.2 ⟨a', ha'I, hb4⟩⟩)
    exfalso
    simp only [mem_union, not_or] at hb1 hb1'
    obtain ⟨⟨h1a, h2a⟩, h3a⟩ := hb1
    obtain ⟨⟨h1a', h2a'⟩, h3a'⟩ := hb1'
    have h4 : ω ∈ tubeEvent μ (η / 4 * s) (δ / 2 * s) (z a) (z a') := by
      simpa [B₄] using hb4
    simp only [B₁, B₂, B₃, mem_ofPred_eq, not_not, not_lt] at h1a h2a h3a h1a' h2a' h3a'
    have hmem := lemma4_det hβ hgh hgpos (mem_sqBox_net p₀ p hgpos) (mem_sqBox_net p₀ q' hgpos)
      hpC hqC h1a h1a' h3a h3a' h4
    refine hnot (tubeEvent_mono ?_ ?_ p q' hmem)
    · have hg1r : (1 : ℝ) ≤ g := by exact_mod_cast hgpos
      have k1 : (M : ℝ) * g ≤ M * (2 * γ * s) := mul_le_mul_of_nonneg_left hg2γ hM0
      have k2 : (M : ℝ) * 1 ≤ M * g := mul_le_mul_of_nonneg_left hg1r hM0
      have k3 : β * g ≤ β * (2 * γ * s) := mul_le_mul_of_nonneg_left hg2γ hβ0
      have k4 : γ * (2000 * (M + β + 1)) * s ≤ η * s := mul_le_mul_of_nonneg_right hγη hspos.le
      have k5 : (0 : ℝ) ≤ β * (γ * s) := by positivity
      linarith
    · have k1 : γ * s ≤ δ / 200 * s := mul_le_mul_of_nonneg_right hγδ hspos.le
      linarith
  -- the union bound
  have hB₁ : ∀ a, P (B₁ a) ≤ ε₁ := fun a => (hN.smallAt hP h₁ (z a)).trans hh₁
  have hB₂ : ∀ a, P (B₂ a) ≤ ε₁ := by
    intro a
    have hx : x₀ ≤ η * s / 16 := by
      rw [div_le_iff₀ hη] at hsx; linarith
    exact (le_iSup (fun z' : ℤ × ℤ => P {ω | η * s / 16 < segCost ω (hseq z') 0 (2 * h₁)})
      (z a)).trans (hx₀ _ hx)
  have hB₃ : ∀ a, P (B₃ a) ≤ ε₁ := by
    intro a
    refine (measure_not_l2Good_le hN hP (z a) (2 * g)).trans ?_
    exact (pow_le_pow_of_le_one zero_le (by norm_num) (by omega)).trans (hG₀ g hgG)
  have hB₄ : ∀ a ∈ I, ∀ a' ∈ I, P (B₄ a a') ≤ ε₂ := by
    intro a ha a' ha'
    refine hs₃ s hs₃' (z a) (z a') ?_
    rw [hI, Finset.mem_Icc] at ha ha'
    have e : z a' - z a = (((g : ℤ) * (a'.1 - a.1) : ℤ), ((g : ℤ) * (a'.2 - a.2) : ℤ)) := by
      simp only [hz, Prod.ext_iff, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add]
      constructor <;> ring
    rw [← toPlane_sub, e]
    refine (norm_le_abs_add_abs _).trans ?_
    simp only [toPlane, Matrix.cons_val_zero, Matrix.cons_val_one]
    push_cast
    rw [abs_mul, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ g by positivity)]
    have d1 : |((a'.1 - a.1 : ℤ) : ℝ)| ≤ 2 * N' := by
      rw [← Int.cast_abs]
      have : |a'.1 - a.1| ≤ 2 * (N' : ℤ) := by
        rw [abs_le]; obtain ⟨⟨_, _⟩, ⟨_, _⟩⟩ := ha; obtain ⟨⟨_, _⟩, ⟨_, _⟩⟩ := ha'
        constructor <;> omega
      exact_mod_cast this
    have d2 : |((a'.2 - a.2 : ℤ) : ℝ)| ≤ 2 * N' := by
      rw [← Int.cast_abs]
      have : |a'.2 - a.2| ≤ 2 * (N' : ℤ) := by
        rw [abs_le]; obtain ⟨⟨_, _⟩, ⟨_, _⟩⟩ := ha; obtain ⟨⟨_, _⟩, ⟨_, _⟩⟩ := ha'
        constructor <;> omega
      exact_mod_cast this
    push_cast at d1 d2
    have hg0 : (0 : ℝ) ≤ g := by positivity
    have k1 : (g : ℝ) * |(a'.1 : ℝ) - a.1| ≤ g * (2 * N') := mul_le_mul_of_nonneg_left d1 hg0
    have k2 : (g : ℝ) * |(a'.2 : ℝ) - a.2| ≤ g * (2 * N') := mul_le_mul_of_nonneg_left d2 hg0
    have k3 : (g : ℝ) * (2 * N') ≤ 2 * γ * s * (2 * N') :=
      mul_le_mul_of_nonneg_right hg2γ (by positivity)
    linarith
  calc P {ω | ∃ p ∈ V, ∃ q ∈ V, p ∈ usableSet (badSet M ω) ∧
        q ∈ usableSet (badSet M ω) ∧ ω ∉ tubeEvent μ (η * s) (δ * s) p q}
      ≤ P ((⋃ a ∈ I, (B₁ a ∪ B₂ a ∪ B₃ a)) ∪ ⋃ a ∈ I, ⋃ a' ∈ I, B₄ a a') := measure_mono hsub
    _ ≤ (∑ a ∈ I, (P (B₁ a) + P (B₂ a) + P (B₃ a))) + ∑ a ∈ I, ∑ a' ∈ I, P (B₄ a a') := by
        refine (measure_union_le _ _).trans (add_le_add ?_ ?_)
        · refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
          exact (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
        · refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
          exact measure_biUnion_finset_le _ _
    _ ≤ (∑ _a ∈ I, (ε₁ + ε₁ + ε₁)) + ∑ a ∈ I, ∑ a' ∈ I, ε₂ := by
        exact add_le_add (Finset.sum_le_sum fun a _ =>
          add_le_add (add_le_add (hB₁ a) (hB₂ a)) (hB₃ a))
          (Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun a' ha' => hB₄ a ha a' ha')
    _ = (Kn * ε₁ + Kn * ε₁ + Kn * ε₁) + Kn * (Kn * ε₂) := by
        rw [Finset.sum_const, Finset.sum_const, Finset.sum_const, hIcard, nsmul_eq_mul,
          nsmul_eq_mul, nsmul_eq_mul]
        ring
    _ = q + q + q + q := by
        have e1 : (Kn : ℝ≥0∞) * ε₁ = q := ENNReal.mul_div_cancel hKn0 hKnt
        have e2 : (Kn : ℝ≥0∞) * ε₂ = ε₁ := ENNReal.mul_div_cancel hKn0 hKnt
        rw [e2, e1]
    _ = (τ / 2 / 2 + τ / 2 / 2) + (τ / 2 / 2 + τ / 2 / 2) := by rw [hq]; ring
    _ = τ := by rw [ENNReal.add_halves, ENNReal.add_halves]

end AhlbergHoffman.R413
