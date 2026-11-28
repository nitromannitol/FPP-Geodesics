/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartE.Infra.BoxWeight.Defs
public import AhlbergHoffman.A2.Shape.MomentsAux
public import AhlbergHoffman.A2.Statements.AssumptionA2

/-!
# The box weight `W_{K_R}`: finiteness, passage-time bound, integrability

API of `edgeBoxWeight R ω = W_{K_R}(ω)`, used in the proof that the corner end intervals are empty:

* the set of edges of the box `K_R` is finite and `edgeBoxWeight` is the finite sum of the weights
  over it (`finite_isBoxEdge`, `edgeBoxWeight_eq_sum`);
* `passageTime_le_edgeBoxWeight`: for `x, y ∈ K_R` the passage time `T(x, y)` is at most `W_{K_R}`,
  through the L-shaped path `x → (y₁, x₂) → y` whose edges are distinct edges of the box;
* `memLp_two_edgeBoxWeight`.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal

namespace AhlbergHoffman.A2.PartE

/-- The set of edges of the box `K_R` is finite. -/
theorem finite_isBoxEdge (R : ℕ) : {e : Edge | PartB.IsBoxEdge R e}.Finite := by
  classical
  have hsub : {e : Edge | PartB.IsBoxEdge R e} ⊆
      Subtype.val ⁻¹' (↑((Finset.Icc (-(R : ℤ)) R ×ˢ Finset.Icc (-(R : ℤ)) R).sym2) :
        Set (Sym2 (ℤ × ℤ))) := by
    intro e he
    simp only [mem_preimage, Finset.mem_coe, Finset.mem_sym2_iff, Finset.mem_product,
      Finset.mem_Icc]
    intro v hv
    have h := he v hv
    rw [max_le_iff, abs_le, abs_le] at h
    omega
  exact (Set.Finite.preimage Subtype.val_injective.injOn (Finset.finite_toSet _)).subset hsub

/-- `W_{K_R}` is the finite sum of the weights over the edges of `K_R`. -/
theorem edgeBoxWeight_eq_sum (R : ℕ) (ω : Config) :
    edgeBoxWeight R ω = ∑ e ∈ (finite_isBoxEdge R).toFinset, (ω e : ℝ) :=
  finsum_mem_eq_finite_toFinset_sum _ (finite_isBoxEdge R)

/-- The weight of a finite set of box edges is at most `W_{K_R}`. -/
theorem sum_le_edgeBoxWeight_of_subset {R : ℕ} {ω : Config} {F : Finset Edge}
    (hF : ∀ e ∈ F, PartB.IsBoxEdge R e) : ∑ e ∈ F, (ω e : ℝ) ≤ edgeBoxWeight R ω := by
  rw [edgeBoxWeight_eq_sum]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun e _ _ => NNReal.coe_nonneg _
  intro e he
  exact (finite_isBoxEdge R).mem_toFinset.2 (hF e he)

/-- The passage time along a chain of steps is at most the sum of the step bounds. -/
private theorem edgeBoxWeight_passageTime_le_sum_Ico (ω : Config) (u : ℤ → ℤ × ℤ) (f : ℤ → ℝ)
    (hu : ∀ i, (passageTime ω (u i) (u (i + 1)) : ℝ) ≤ f i) {a b : ℤ} (hab : a ≤ b) :
    (passageTime ω (u a) (u b) : ℝ) ≤ ∑ i ∈ Finset.Ico a b, f i := by
  induction b, hab using Int.leInduction with
  | base => simp [Shape.passageTime_self]
  | succ b hb ih =>
    have hIco : Finset.Ico a (b + 1) = insert b (Finset.Ico a b) := by
      ext i
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    rw [hIco, Finset.sum_insert (by simp)]
    have h1 : (passageTime ω (u a) (u (b + 1)) : ℝ) ≤
        passageTime ω (u a) (u b) + passageTime ω (u b) (u (b + 1)) := by
      exact_mod_cast Shape.passageTime_triangle ω (u a) (u b) (u (b + 1))
    linarith [hu b]

/-- The two-sided version of `edgeBoxWeight_passageTime_le_sum_Ico`. -/
private theorem edgeBoxWeight_passageTime_le_sum_minmax (ω : Config) (u : ℤ → ℤ × ℤ) (f : ℤ → ℝ)
    (hu : ∀ i, (passageTime ω (u i) (u (i + 1)) : ℝ) ≤ f i) (a b : ℤ) :
    (passageTime ω (u a) (u b) : ℝ) ≤ ∑ i ∈ Finset.Ico (min a b) (max a b), f i := by
  rcases le_total a b with hab | hab
  · rw [min_eq_left hab, max_eq_right hab]
    exact edgeBoxWeight_passageTime_le_sum_Ico ω u f hu hab
  · rw [min_eq_right hab, max_eq_left hab, Shape.passageTime_symm]
    exact edgeBoxWeight_passageTime_le_sum_Ico ω u f hu hab

/-- The passage time along the horizontal row `{second coordinate = c}`. -/
private theorem edgeBoxWeight_row_le (ω : Config) (c a b : ℤ) :
    (passageTime ω (a, c) (b, c) : ℝ) ≤
      ∑ i ∈ Finset.Ico (min a b) (max a b), (ω (hEdge (i, c)) : ℝ) := by
  refine edgeBoxWeight_passageTime_le_sum_minmax ω (fun i => (i, c))
    (fun i => (ω (hEdge (i, c)) : ℝ)) (fun i => ?_) a b
  have h := passageTime_le_hEdge ω (i, c)
  simp only [Prod.mk_add_mk, add_zero] at h
  exact_mod_cast h

/-- The passage time along the vertical column `{first coordinate = d}`. -/
private theorem edgeBoxWeight_col_le (ω : Config) (d a b : ℤ) :
    (passageTime ω (d, a) (d, b) : ℝ) ≤
      ∑ j ∈ Finset.Ico (min a b) (max a b), (ω (vEdge (d, j)) : ℝ) := by
  refine edgeBoxWeight_passageTime_le_sum_minmax ω (fun j => (d, j))
    (fun j => (ω (vEdge (d, j)) : ℝ)) (fun j => ?_) a b
  have h := passageTime_le_vEdge ω (d, j)
  simp only [Prod.mk_add_mk, add_zero] at h
  exact_mod_cast h

private theorem edgeBoxWeight_isBoxEdge_hEdge {R : ℕ} {i c : ℤ} (hc : |c| ≤ R) (hi : -(R : ℤ) ≤ i)
    (hi' : i + 1 ≤ R) : PartB.IsBoxEdge R (hEdge (i, c)) := by
  intro v hv
  simp only [hEdge, Sym2.mem_iff] at hv
  rw [abs_le] at hc
  rcases hv with rfl | rfl <;> simp only [Prod.mk_add_mk, max_le_iff, abs_le] <;> omega

private theorem edgeBoxWeight_isBoxEdge_vEdge {R : ℕ} {d j : ℤ} (hd : |d| ≤ R) (hj : -(R : ℤ) ≤ j)
    (hj' : j + 1 ≤ R) : PartB.IsBoxEdge R (vEdge (d, j)) := by
  intro v hv
  simp only [vEdge, Sym2.mem_iff] at hv
  rw [abs_le] at hd
  rcases hv with rfl | rfl <;> simp only [Prod.mk_add_mk, max_le_iff, abs_le] <;> omega

private theorem edgeBoxWeight_hEdge_injective (c : ℤ) : Function.Injective fun i : ℤ => hEdge (i, c) := by
  intro i i' h
  have h' : s((i, c), (i, c) + (1, 0)) = s((i', c), (i', c) + (1, 0)) :=
    congrArg Subtype.val h
  simp only [Prod.mk_add_mk, add_zero, Sym2.eq_iff, Prod.mk.injEq] at h'
  omega

private theorem edgeBoxWeight_vEdge_injective (d : ℤ) : Function.Injective fun j : ℤ => vEdge (d, j) := by
  intro j j' h
  have h' : s((d, j), (d, j) + (0, 1)) = s((d, j'), (d, j') + (0, 1)) :=
    congrArg Subtype.val h
  simp only [Prod.mk_add_mk, add_zero, Sym2.eq_iff, Prod.mk.injEq] at h'
  omega

private theorem edgeBoxWeight_hEdge_ne_vEdge (i c d j : ℤ) : hEdge (i, c) ≠ vEdge (d, j) := by
  intro h
  have h' : s((i, c), (i, c) + (1, 0)) = s((d, j), (d, j) + (0, 1)) := congrArg Subtype.val h
  simp only [Prod.mk_add_mk, add_zero, Sym2.eq_iff, Prod.mk.injEq] at h'
  omega

/-- For `x, y ∈ K_R`, `T(x, y) ≤ W_{K_R}`: the L-shaped path `x → (y₁, x₂) → y` runs along
distinct edges of the box. -/
theorem passageTime_le_edgeBoxWeight {ω : Config} {R : ℕ} {x y : ℤ × ℤ}
    (hx : max |x.1| |x.2| ≤ R) (hy : max |y.1| |y.2| ≤ R) :
    (passageTime ω x y : ℝ) ≤ edgeBoxWeight R ω := by
  classical
  obtain ⟨x1, x2⟩ := x
  obtain ⟨y1, y2⟩ := y
  simp only [max_le_iff] at hx hy
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  have hx1' := abs_le.1 hx1
  have hx2' := abs_le.1 hx2
  have hy1' := abs_le.1 hy1
  have hy2' := abs_le.1 hy2
  set I₁ : Finset ℤ := Finset.Ico (min x1 y1) (max x1 y1) with hI₁
  set I₂ : Finset ℤ := Finset.Ico (min x2 y2) (max x2 y2) with hI₂
  have htri : (passageTime ω (x1, x2) (y1, y2) : ℝ) ≤
      passageTime ω (x1, x2) (y1, x2) + passageTime ω (y1, x2) (y1, y2) := by
    exact_mod_cast Shape.passageTime_triangle ω (x1, x2) (y1, x2) (y1, y2)
  have hrow := edgeBoxWeight_row_le ω x2 x1 y1
  have hcol := edgeBoxWeight_col_le ω y1 x2 y2
  have hsum : ∑ i ∈ I₁, (ω (hEdge (i, x2)) : ℝ) + ∑ j ∈ I₂, (ω (vEdge (y1, j)) : ℝ) ≤
      edgeBoxWeight R ω := by
    have hdisj : Disjoint (I₁.image fun i => hEdge (i, x2)) (I₂.image fun j => vEdge (y1, j)) := by
      rw [Finset.disjoint_left]
      intro e he he'
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 he
      obtain ⟨j, -, hj⟩ := Finset.mem_image.1 he'
      exact edgeBoxWeight_hEdge_ne_vEdge i x2 y1 j hj.symm
    rw [← Finset.sum_image (f := fun e : Edge => (ω e : ℝ))
        (fun i _ i' _ h => edgeBoxWeight_hEdge_injective x2 h),
      ← Finset.sum_image (f := fun e : Edge => (ω e : ℝ))
        (fun j _ j' _ h => edgeBoxWeight_vEdge_injective y1 h),
      ← Finset.sum_union hdisj]
    refine sum_le_edgeBoxWeight_of_subset fun e he => ?_
    rcases Finset.mem_union.1 he with he | he
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 he
      rw [hI₁, Finset.mem_Ico] at hi
      exact edgeBoxWeight_isBoxEdge_hEdge hx2 (by omega) (by omega)
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 he
      rw [hI₂, Finset.mem_Ico] at hj
      exact edgeBoxWeight_isBoxEdge_vEdge hy1 (by omega) (by omega)
  linarith

/-- Under A2 (ii), `W_{K_R} ∈ L²`: a finite sum of edge weights, each in `L^{2+ε} ⊆ L²`. -/
theorem memLp_two_edgeBoxWeight {P : Measure Config} [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (R : ℕ) : MemLp (edgeBoxWeight R) 2 P := by
  obtain ⟨ε, hε, hm⟩ := hP.moment
  have h2 : (2 : ℝ≥0∞) ≤ ENNReal.ofReal (2 + ε) := by
    rw [← ENNReal.ofReal_ofNat 2]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have h : edgeBoxWeight R = ∑ e ∈ (finite_isBoxEdge R).toFinset, fun ω : Config => (ω e : ℝ) := by
    funext ω
    rw [edgeBoxWeight_eq_sum, Finset.sum_apply]
  rw [h]
  exact memLp_finsetSum' _ fun e _ => (memLp_weight hε hm e).mono_exponent h2

end AhlbergHoffman.A2.PartE
