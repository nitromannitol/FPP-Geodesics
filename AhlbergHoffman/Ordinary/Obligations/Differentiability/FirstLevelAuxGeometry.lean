/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Ordinary.Obligations.Differentiability.FirstLevelAuxPath

/-!
# Helpers for the first-level estimate: stopping at a maximum and concatenation

Source: Part I, Section 5 ((5.1): "A path of defect `< -d` can be stopped at a
vertex of maximum `F` because its discarded suffix has nonnegative defect"; the witness followed by the continuation).

* `FirstLevelAux.witnessEv`, `FirstLevelAux.contEv`: the events `W v` (a path from `S₀` to `v` inside the box and the
  sublevel set `{F ≤ F v}` of defect `< -d`) and `G v` (the continuation event of the hypothesis);
* `FirstLevelAux.exists_stop`: stopping a path at a vertex of maximal level;
* `FirstLevelAux.exists_concat`: concatenation of two lattice paths, cost additive;
* `FirstLevelAux.subset_biUnion_witnessEv`, `FirstLevelAux.inter_subset_target`: the two inclusions of (5.1);
* `FirstLevelAux.measurableSet_witnessEv`, `FirstLevelAux.measurableSet_contEv`: the witness event is a cylinder event
  on the bonds with both ends at level at most `F v`, the continuation event one on the bonds with an end above it.
-/

@[expose] public section

open MeasureTheory Set

namespace AhlbergHoffman.Ordinary.FirstLevelAux

/-! ### The finite box -/

/-- The box `{|x| ≤ X, |r| ≤ Y}` contains finitely many sites. -/
theorem finite_box (b X Y : ℝ) : {y : ℤ × ℤ | |((y.1 : ℤ) : ℝ)| ≤ X ∧ |R413.rc b y| ≤ Y}.Finite := by
  refine ((Set.finite_Icc (-⌈X⌉) ⌈X⌉).prod
    (Set.finite_Icc (-⌈Y + |b| * X⌉) ⌈Y + |b| * X⌉)).subset ?_
  rintro ⟨x, y⟩ ⟨h1, h2⟩
  have hx := abs_le.1 h1
  have hX := Int.le_ceil X
  have hy : |((y : ℤ) : ℝ)| ≤ Y + |b| * X := by
    have e : ((y : ℤ) : ℝ) = R413.rc b (x, y) + b * ((x : ℤ) : ℝ) := by simp [R413.rc]
    rw [e]
    calc |R413.rc b (x, y) + b * ((x : ℤ) : ℝ)| ≤ |R413.rc b (x, y)| + |b * ((x : ℤ) : ℝ)| := abs_add_le _ _
      _ ≤ Y + |b| * X := by
        rw [abs_mul]
        exact add_le_add h2 (mul_le_mul_of_nonneg_left h1 (abs_nonneg b))
  have hy' := abs_le.1 hy
  have hY := Int.le_ceil (Y + |b| * X)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact Int.cast_le (R := ℝ) |>.1 (by push_cast; linarith)
  · exact Int.cast_le (R := ℝ) |>.1 (by linarith)
  · exact Int.cast_le (R := ℝ) |>.1 (by push_cast; linarith)
  · exact Int.cast_le (R := ℝ) |>.1 (by linarith)

/-! ### Stopping at a maximum -/

/-- A path of defect `< -d` can be stopped at a vertex of maximal level: the discarded suffix has nonnegative cost and
does not gain level. -/
theorem exists_stop {ω : Config} {Φ : ℤ × ℤ → ℝ} {z : ℕ → ℤ × ℤ} {l : ℕ} {d : ℝ}
    (hc : R413.segCost ω z 0 l < Φ (z l) - Φ (z 0) - d) :
    ∃ m ≤ l, (∀ k ≤ m, Φ (z k) ≤ Φ (z m)) ∧ R413.segCost ω z 0 m < Φ (z m) - Φ (z 0) - d := by
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image (Finset.range (l + 1)) (fun k => Φ (z k)) ⟨0, by simp⟩
  have hml : m ≤ l := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
  have hk : ∀ k ≤ l, Φ (z k) ≤ Φ (z m) := fun k hk => hmax k (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
  have h1 := R413.segCost_add (ω := ω) (z := z) (Nat.zero_le m) hml
  have h2 := R413.segCost_nonneg ω z m l
  have h3 := hk l le_rfl
  exact ⟨m, hml, fun k hkm => hk k (hkm.trans hml), by linarith⟩

/-! ### Concatenation -/

/-- Two lattice paths, the second starting where the first ends, concatenate to a lattice path whose cost is the sum. -/
theorem exists_concat {z z' : ℕ → ℤ × ℤ} {l l' : ℕ} (hz : R413.IsLPath z l) (hz' : R413.IsLPath z' l')
    (hv : z l = z' 0) :
    ∃ u : ℕ → ℤ × ℤ, R413.IsLPath u (l + l') ∧ (∀ k ≤ l, u k = z k) ∧ (∀ j ≤ l', u (l + j) = z' j) ∧
      ∀ ω : Config, R413.segCost ω u 0 (l + l') = R413.segCost ω z 0 l + R413.segCost ω z' 0 l' := by
  classical
  refine ⟨fun k => if k < l then z k else z' (k - l), ?_⟩
  have hu1 : ∀ k ≤ l, (fun k => if k < l then z k else z' (k - l)) k = z k := by
    intro k hk
    by_cases h : k < l
    · simp [h]
    · have : k = l := le_antisymm hk (not_lt.1 h)
      subst this
      simp [hv]
  have hu2 : ∀ j, (fun k => if k < l then z k else z' (k - l)) (l + j) = z' j := by
    intro j
    simp
  refine ⟨?_, fun k hk => hu1 k hk, fun j _ => hu2 j, fun ω => ?_⟩
  · intro k hk
    by_cases hkl : k < l
    · rw [hu1 k hkl.le, hu1 (k + 1) hkl]
      exact hz k hkl
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hkl)
      have e2 := hu2 (j + 1)
      rw [← Nat.add_assoc] at e2
      rw [hu2 j, e2]
      exact hz' j (by omega)
  · rw [← R413.segCost_add (Nat.zero_le l) (Nat.le_add_right l l')]
    congr 1
    · unfold R413.segCost
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' := (Finset.mem_Ico.1 hk).2
      rw [hu1 k hk'.le, hu1 (k + 1) hk']
    · unfold R413.segCost
      rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, Finset.range_eq_Ico]
      refine Finset.sum_congr rfl fun k hk => ?_
      have e2 := hu2 (k + 1)
      rw [← Nat.add_assoc] at e2
      rw [hu2 k, e2]

/-! ### The mesh column -/

/-- The mesh column `h* (⌊x / h*⌋ + 2)` lies between `x + h*` and `x + 2 h*`. -/
theorem mesh_column_bounds {hstar : ℕ} (hh : 1 ≤ hstar) (x : ℤ) :
    x + hstar ≤ (hstar : ℤ) * (x / hstar + 2) ∧ (hstar : ℤ) * (x / hstar + 2) ≤ x + 2 * hstar := by
  have h0 : (0 : ℤ) < hstar := by exact_mod_cast hh
  have e := Int.mul_ediv_add_emod x hstar
  have h1 := Int.emod_nonneg x (ne_of_gt h0)
  have h2 := Int.emod_lt_of_pos x h0
  rw [mul_add]
  constructor <;> linarith

/-! ### The two events -/

/-- The witness event `W v` (Part I, Section 5 and (5.1)): a path from `S₀` to `v`, inside the box `{|x| ≤ X, |r| ≤ Y}` and
the sublevel set `{F ≤ F v}`, of defect `< -d`. -/
def witnessEv (m₀ a b X Y d : ℝ) (S₀ : Set (ℤ × ℤ)) (v : ℤ × ℤ) : Set Config :=
  pathEv (· ∈ S₀) (· = v)
    (fun y => |((y.1 : ℤ) : ℝ)| ≤ X ∧ |R413.rc b y| ≤ Y ∧ R413.linZ m₀ a b y ≤ R413.linZ m₀ a b v)
    (fun _ _ => True)
    (fun y y' => Set.Iio (R413.linZ m₀ a b y' - R413.linZ m₀ a b y - d))

/-- The continuation event from the site `v` to the column `J` (Part I, Section 5), as in the hypothesis. -/
def contEv (m₀ a b : ℝ) (w hstar : ℕ) (C : ℝ) (v : ℤ × ℤ) (J : ℤ) : Set Config :=
  pathEv (· = v) (fun y => y.1 = J)
    (fun y => |(((y.1 - v.1 : ℤ)) : ℝ)| ≤ 2 * hstar + C * w ∧ |R413.rc b y - R413.rc b v| ≤ C * w)
    (fun y y' => R413.linZ m₀ a b v < R413.linZ m₀ a b y ∨ R413.linZ m₀ a b v < R413.linZ m₀ a b y')
    (fun _ y' => Set.Iic (R413.linZ m₀ a b y' - R413.linZ m₀ a b v + C * w))

/-- The witness event is a cylinder event on the bonds with both ends at level at most `F v`. -/
theorem measurableSet_witnessEv (m₀ a b X Y d : ℝ) (S₀ : Set (ℤ × ℤ)) (v : ℤ × ℤ) :
    MeasurableSet[cylinderEvents {e : Edge | ∀ y ∈ (e : Sym2 (ℤ × ℤ)),
      R413.linZ m₀ a b y ≤ R413.linZ m₀ a b v}] (witnessEv m₀ a b X Y d S₀ v) := by
  refine Shape.measurableSet_cylinderEvents_of_dependsOn
    (measurableSet_pathEv _ _ _ _ _ fun _ _ => measurableSet_Iio) ?_
  refine dependsOn_pathEv _ _ _ _ _ _ fun y y' hadj hy hy' _ => ?_
  intro u hu
  rw [R413.coe_toEdge hadj] at hu
  rcases Sym2.mem_iff.1 hu with rfl | rfl
  · exact hy.2.2
  · exact hy'.2.2

/-- The continuation event is a cylinder event on the bonds with an end strictly above the level `F v`. -/
theorem measurableSet_contEv (m₀ a b : ℝ) (w hstar : ℕ) (C : ℝ) (v : ℤ × ℤ) (J : ℤ) :
    MeasurableSet[cylinderEvents {e : Edge | ∃ y ∈ (e : Sym2 (ℤ × ℤ)),
      R413.linZ m₀ a b v < R413.linZ m₀ a b y}] (contEv m₀ a b w hstar C v J) := by
  refine Shape.measurableSet_cylinderEvents_of_dependsOn
    (measurableSet_pathEv _ _ _ _ _ fun _ _ => measurableSet_Iic) ?_
  refine dependsOn_pathEv _ _ _ _ _ _ fun y y' hadj _ _ hE => ?_
  rw [Set.mem_ofPred_eq, R413.coe_toEdge hadj]
  rcases hE with h | h
  · exact ⟨y, Sym2.mem_mk_left _ _, h⟩
  · exact ⟨y', Sym2.mem_mk_right _ _, h⟩

/-! ### The two inclusions of (5.1) -/

/-- The event of a path from `S₀` in the box of defect `< -d` is covered by the witness events of the sites of the box
(a path is stopped at its first vertex of maximal level). -/
theorem subset_biUnion_witnessEv (m₀ a b X Y d : ℝ) (S₀ : Set (ℤ × ℤ)) (V : Finset (ℤ × ℤ))
    (hV : ∀ y : ℤ × ℤ, |((y.1 : ℤ) : ℝ)| ≤ X → |R413.rc b y| ≤ Y → y ∈ V) :
    {ω : Config | ∃ (z : ℕ → ℤ × ℤ) (l : ℕ), R413.IsLPath z l ∧ z 0 ∈ S₀ ∧
        (∀ k ≤ l, |((z k).1 : ℝ)| ≤ X ∧ |R413.rc b (z k)| ≤ Y) ∧
        R413.segCost ω z 0 l < R413.linZ m₀ a b (z l) - R413.linZ m₀ a b (z 0) - d} ⊆
      ⋃ v ∈ V, witnessEv m₀ a b X Y d S₀ v := by
  rintro ω ⟨z, l, hz, h0, hbox, hc⟩
  obtain ⟨m, hml, hmax, hcm⟩ := exists_stop (Φ := R413.linZ m₀ a b) hc
  rw [Set.mem_iUnion₂]
  refine ⟨z m, hV _ (hbox m hml).1 (hbox m hml).2, z, m, ?_, h0, rfl, fun k _ => trivial, fun k hk => ?_, ?_⟩
  · exact fun k hk => hz k (lt_of_lt_of_le hk hml)
  · exact ⟨(hbox k (hk.trans hml)).1, (hbox k (hk.trans hml)).2, hmax k hk⟩
  · exact hcm

/-- A witness followed by the continuation lies in the target event of (5.1). -/
theorem inter_subset_target (m₀ a b X Y d : ℝ) (S₀ : Set (ℤ × ℤ)) (w hstar : ℕ) (C : ℝ)
    (v : ℤ × ℤ) :
    witnessEv m₀ a b X Y d S₀ v ∩ contEv m₀ a b w hstar C v ((hstar : ℤ) * (v.1 / hstar + 2)) ⊆
      {ω : Config | ∃ (z : ℕ → ℤ × ℤ) (l : ℕ), R413.IsLPath z l ∧ z 0 ∈ S₀ ∧ (hstar : ℤ) ∣ (z l).1 ∧
        (∀ k ≤ l, |((z k).1 : ℝ)| ≤ X + 2 * hstar + C * w ∧ |R413.rc b (z k)| ≤ Y + C * w) ∧
        R413.segCost ω z 0 l < R413.linZ m₀ a b (z l) - R413.linZ m₀ a b (z 0) - (d - C * w)} := by
  rintro ω ⟨⟨z, l, hz, h0, hv, -, hbox, hc⟩, ⟨z', l', hz', hv', hJ, -, hbox', hc'⟩⟩
  obtain ⟨u, hu, hu1, hu2, hucost⟩ := exists_concat hz hz' (hv.trans hv'.symm)
  have hC1 := (hbox' 0 (Nat.zero_le _)).1
  have hC2 := (hbox' 0 (Nat.zero_le _)).2
  rw [hv'] at hC1 hC2
  simp only [sub_self, Int.cast_zero, abs_zero] at hC1 hC2
  have hvbox := hbox l le_rfl
  rw [hv] at hvbox
  have hnn : (0 : ℝ) ≤ 2 * hstar + C * w := hC1
  have hc1 : R413.segCost ω z 0 l < R413.linZ m₀ a b (z l) - R413.linZ m₀ a b (z 0) - d := hc
  have hc2 : R413.segCost ω z' 0 l' ≤ R413.linZ m₀ a b (z' l') - R413.linZ m₀ a b v + C * w := hc'
  rw [hv] at hc1
  refine ⟨u, l + l', hu, ?_, ?_, fun k hk => ?_, ?_⟩
  · rw [hu1 0 (Nat.zero_le _)]
    exact h0
  · rw [hu2 l' le_rfl, hJ]
    exact Dvd.intro _ rfl
  · rcases le_or_gt k l with hkl | hkl
    · rw [hu1 k hkl]
      have := hbox k hkl
      exact ⟨by linarith [this.1], by linarith [this.2.1]⟩
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hkl.le
      have hj : j ≤ l' := by omega
      rw [hu2 j hj]
      have h1 := hbox' j hj
      have e1 := abs_le.1 h1.1
      have e2 := abs_le.1 h1.2
      have e3 := abs_le.1 hvbox.1
      have e4 := abs_le.1 hvbox.2.1
      push_cast at e1
      refine ⟨abs_le.2 ⟨by linarith [e1.1, e3.1], by linarith [e1.2, e3.2]⟩,
        abs_le.2 ⟨by linarith [e2.1, e4.1], by linarith [e2.2, e4.2]⟩⟩
  · rw [hucost ω, hu2 l' le_rfl, hu1 0 (Nat.zero_le _)]
    linarith

end AhlbergHoffman.Ordinary.FirstLevelAux
