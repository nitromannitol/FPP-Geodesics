/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Core
public import AhlbergHoffman.Bigeo.Part2.SelectedAux
public import AhlbergHoffman.Bigeo.Part2.GainBoundAux2

/-!
# Union environments preserve selected bigeodesics

Finiteness of the widening regions, comparison of `Y^{k,R}` with the union environment `Y^{k,y,R}`,
and survival of a bigeodesic with its label (`union_preserves`).
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.Bigeo.Part2

variable {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)}

theorem sym2_exists (s : Sym2 (ℤ × ℤ)) : ∃ a b, s = s(a, b) :=
  Sym2.ind (fun a b => ⟨a, b, rfl⟩) s

theorem height_eq (S : PertSetup μ D₀) {e : Edge} {a b : ℤ × ℤ} (he : (e : Sym2 (ℤ × ℤ)) = s(a, b)) :
    S.height e = max (S.J.x2 a).natAbs (S.J.x2 b).natAbs := by
  unfold PertSetup.height
  rw [he]
  rfl

theorem abs_x2_le_height (S : PertSetup μ D₀) (e : Edge) {w : ℤ × ℤ} (hw : w ∈ (e : Sym2 (ℤ × ℤ))) :
    |S.J.x2 w| ≤ S.height e := by
  obtain ⟨a, b, hab⟩ := sym2_exists e
  rw [hab] at hw
  rw [height_eq S hab, Int.abs_eq_natAbs]
  rcases Sym2.mem_iff.1 hw with rfl | rfl
  · exact_mod_cast le_max_left _ _
  · exact_mod_cast le_max_right _ _

/-- A grid step changes the first chart coordinate by at most one. -/
theorem abs_x1_step_le (J : Chart μ D₀) {u v : ℤ × ℤ} (h : grid.Adj u v) :
    |J.x1 v - J.x1 u| ≤ 1 := by
  have := J.F.adj_grid h
  rw [Planar.squareLattice_adj_iff] at this
  simp only [Chart.x1]
  rw [abs_le]
  omega

theorem abs_x1_le (J : Chart μ D₀) {π : ℕ → ℤ × ℤ} (hadj : ∀ n, grid.Adj (π n) (π (n + 1)))
    {y : ℤ} (h0 : J.x1 (π 0) = y) (n : ℕ) : |J.x1 (π n) - y| ≤ n := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    have := abs_x1_step_le J (hadj n)
    push_cast
    rw [abs_le] at *
    omega

/-- The widening regions are finite. -/
theorem region_finite (S : PertSetup μ D₀) (k : ℤ) (R : ℕ) : (S.region k R).Finite := by
  set c : ℤ := ⌈1 + ((R : ℝ) + S.H₀) / S.J.s⌉ with hc
  set V : Set (ℤ × ℤ) := S.J.F.R ⁻¹' (Set.Icc (k - c) (k + c) ×ˢ Set.Icc (-(R : ℤ)) R) with hV
  have hVfin : V.Finite :=
    ((Set.finite_Icc _ _).prod (Set.finite_Icc _ _)).preimage S.J.F.R.injective.injOn
  set T : Set (Sym2 (ℤ × ℤ)) := (fun p : (ℤ × ℤ) × (ℤ × ℤ) => (s(p.1, p.2) : Sym2 (ℤ × ℤ))) ''
    (V ×ˢ V) with hT
  have hTfin : T.Finite := (hVfin.prod hVfin).image _
  refine (hTfin.preimage Subtype.val_injective.injOn).subset ?_
  intro e he
  obtain ⟨a, b, hab⟩ := sym2_exists e
  have hmem : ∀ w ∈ (e : Sym2 (ℤ × ℤ)), w ∈ V := by
    intro w hw
    have h1 := he.2 w hw
    have h2 := abs_x2_le_height S e hw
    have h3 : S.height e ≤ R := he.1
    have hs := S.J.s_pos
    have h4 : |((S.J.x1 w : ℤ) : ℝ) - k| ≤ ((c : ℤ) : ℝ) := by
      refine h1.trans ?_
      have : 1 + ((S.height e : ℝ) + S.H₀) / S.J.s ≤ 1 + ((R : ℝ) + S.H₀) / S.J.s := by
        gcongr
      exact this.trans (Int.le_ceil _)
    rw [abs_le] at h4 h2
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · have : ((k - c : ℤ) : ℝ) ≤ ((S.J.x1 w : ℤ) : ℝ) := by push_cast; linarith [h4.1]
      exact_mod_cast this
    · have : ((S.J.x1 w : ℤ) : ℝ) ≤ ((k + c : ℤ) : ℝ) := by push_cast; linarith [h4.2]
      exact_mod_cast this
    · have := h2.1; have := h3; show -(R : ℤ) ≤ S.J.x2 w; omega
    · have := h2.2; have := h3; show S.J.x2 w ≤ R; omega
  refine ⟨(a, b), ⟨hmem a ?_, hmem b ?_⟩, ?_⟩
  · rw [hab]; exact Sym2.mem_mk_left _ _
  · rw [hab]; exact Sym2.mem_mk_right _ _
  · exact hab.symm

theorem env_le_unionEnv (S : PertSetup μ D₀) (P : Measure Config) (ω : TripleConfig)
    (hbase : ∀ e, baseEnv ω e ≤ S.Xhat P ω e) (k y : ℤ) (R : ℕ) (e : Edge) :
    S.env P k R ω e ≤ S.unionEnv P k y R ω e := by
  classical
  by_cases hk : e ∈ S.region k R
  · simp [PertSetup.env, PertSetup.unionEnv, hk]
  · simp only [PertSetup.env, PertSetup.unionEnv, hk, ite_false]
    split_ifs
    · exact hbase e
    · exact le_rfl

theorem unionEnv_comm (S : PertSetup μ D₀) (P : Measure Config) (k y : ℤ) (R : ℕ) (ω : TripleConfig) :
    S.unionEnv P k y R ω = S.unionEnv P y k R ω := by
  funext e
  classical
  have : (e ∈ S.region k R ∪ S.region y R) ↔ (e ∈ S.region y R ∪ S.region k R) := by
    simp [or_comm]
  simp only [PertSetup.unionEnv, this]

theorem unionEnv_eq_env (S : PertSetup μ D₀) (P : Measure Config) (ω : TripleConfig) (k y : ℤ)
    (R : ℕ) {e : Edge} (hreg : S.height e ≤ R → e ∈ S.region k R) :
    S.unionEnv P k y R ω e = S.env P k R ω e := by
  classical
  by_cases hh : S.height e ≤ R
  · have hk := hreg hh
    simp [PertSetup.env, PertSetup.unionEnv, hk]
  · have hk : e ∉ S.region k R := fun h => hh h.1
    have hy : e ∉ S.region y R := fun h => hh h.1
    simp [PertSetup.env, PertSetup.unionEnv, hk, hy]

theorem unionEnv_eq_env_off (S : PertSetup μ D₀) (P : Measure Config) (ω : TripleConfig) (k y : ℤ)
    (R : ℕ) {e : Edge} (hk : e ∉ S.region k R) (hy : e ∉ S.region y R) :
    S.unionEnv P k y R ω e = S.env P k R ω e := by
  classical
  simp [PertSetup.env, PertSetup.unionEnv, hk, hy]

/-- **Survival**: a bigeodesic of `Y^{k,R}` whose edges of height at most `R` lie in `A_k(R)` stays a
bigeodesic of the union environment, with the same edge weights on its edges and the same label. -/
theorem union_survive
    (h05 : ∀ (ω ω' : Config) (F : Finset Edge), (∀ e ∉ F, ω' e = ω e) → ∀ x y : ℤ × ℤ,
      |(passageTime ω' x y : ℝ) - passageTime ω x y| ≤ ∑ e ∈ F, |(ω' e : ℝ) - ω e|)
    (h07 : ∀ (ω ω' : Config), (∀ e, ω e ≤ ω' e) → ∀ g : ℤ → ℤ × ℤ, IsBigeodesic ω g →
      (∀ (n : ℤ) (e : Edge), (e : Sym2 (ℤ × ℤ)) = s(g n, g (n + 1)) → ω' e = ω e) →
        IsBigeodesic ω' g)
    (S : PertSetup μ D₀) (P : Measure Config) (ω : TripleConfig)
    (hbase : ∀ e, baseEnv ω e ≤ S.Xhat P ω e) (k y : ℤ) (R : ℕ) {g : ℤ → ℤ × ℤ}
    {ρ : Plane →L[ℝ] ℝ} (hg : IsBigeodesic (S.env P k R ω) g)
    (hreg : ∀ (n : ℤ) (e : Edge), (e : Sym2 (ℤ × ℤ)) = s(g n, g (n + 1)) → S.height e ≤ R →
      e ∈ S.region k R)
    (hB : BusemannLinearTo (S.env P k R ω) (upperArm g) ρ) :
    (∀ (n : ℤ) (e : Edge), (e : Sym2 (ℤ × ℤ)) = s(g n, g (n + 1)) →
      S.unionEnv P k y R ω e = S.env P k R ω e) ∧
    IsBigeodesic (S.unionEnv P k y R ω) g ∧
    BusemannLinearTo (S.unionEnv P k y R ω) (upperArm g) ρ := by
  have heq : ∀ (n : ℤ) (e : Edge), (e : Sym2 (ℤ × ℤ)) = s(g n, g (n + 1)) →
      S.unionEnv P k y R ω e = S.env P k R ω e := fun n e he =>
    unionEnv_eq_env S P ω k y R (hreg n e he)
  have hbg := h07 _ _ (env_le_unionEnv S P ω hbase k y R) g hg heq
  refine ⟨heq, hbg, ?_⟩
  classical
  have hfin : ((S.region k R) ∪ (S.region y R)).Finite :=
    (region_finite S k R).union (region_finite S y R)
  refine busemannLinearTo_of_finite_modification h05 (S.env P k R ω) (S.unionEnv P k y R ω)
    hfin.toFinset (fun e he => ?_) (isRay_upperArm hbg) hB
  simp only [Set.Finite.mem_toFinset, Set.mem_union, not_or] at he
  exact unionEnv_eq_env_off S P ω k y R he.1 he.2

/-- Almost surely every raised value is at least `b₀`. -/
theorem ae_le_raiseVar (P : Measure Config) (b₀ : ℝ≥0) (Q : Measure TripleConfig)
    (hQ : IsTripleLaw P b₀ Q) : ∀ᵐ ω ∂Q, ∀ e : Edge, b₀ ≤ raiseVar ω e := by
  rw [ae_all_iff]
  intro e
  rw [ae_iff]
  have hms : MeasurableSet ((Set.univ : Set ℝ≥0) ×ˢ ((Set.univ : Set ℝ) ×ˢ Set.Iio b₀)) :=
    MeasurableSet.univ.prod (MeasurableSet.univ.prod measurableSet_Iio)
  have hset : {ω : TripleConfig | ¬ b₀ ≤ raiseVar ω e} =
      (fun ω : TripleConfig => ω e) ⁻¹' ((Set.univ : Set ℝ≥0) ×ˢ ((Set.univ : Set ℝ) ×ˢ Set.Iio b₀)) := by
    ext ω
    simp [raiseVar]
  rw [hset, ← Measure.map_apply (measurable_pi_apply e) hms, (hQ.2 e).map_eq]
  unfold tripleFactor
  rw [Measure.prod_prod, Measure.prod_prod, ProbabilityTheory.cond_apply measurableSet_Ici]
  have : Set.Ici b₀ ∩ Set.Iio b₀ = ∅ := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Iio, Set.mem_empty_iff_false, iff_false]
    exact fun h => absurd h.2 (not_lt.2 h.1)
  simp [this]

end AhlbergHoffman.Bigeo.Part2
