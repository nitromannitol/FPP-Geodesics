/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.WedgeAux.InnerCone

/-! # Uniform strict angular separation of compact direction sets -/

@[expose] public section

open Set Filter
open scoped Topology

namespace AhlbergHoffman.A2.PartC.OuterConeArcs

open InnerCone

local instance : Fact (0 < (2 * Real.pi : ℝ)) := ⟨by positivity⟩

theorem continuousAt_angleDiff_pair {p q : Circle} (hqp : q ≠ p) :
    ContinuousAt (fun t : Circle × Circle => Circle.angleDiff t.1 t.2) (p, q) := by
  have hne : (q.val.arg : Real.Angle) - (p.val.arg : Real.Angle) ≠ 0 := by
    intro he
    exact hqp (AddCircle.homeomorphCircle'.symm.injective (sub_eq_zero.mp he))
  have hd : Continuous (fun t : Circle × Circle =>
      ((t.2 : ℂ).arg : Real.Angle) - ((t.1 : ℂ).arg : Real.Angle)) :=
    (AddCircle.homeomorphCircle'.symm.continuous.comp continuous_snd).sub
      (AddCircle.homeomorphCircle'.symm.continuous.comp continuous_fst)
  have hi := (AddCircle.continuousAt_equivIco (2 * Real.pi) 0 hne).comp (f := fun t : Circle × Circle =>
      ((t.2 : ℂ).arg : Real.Angle) - ((t.1 : ℂ).arg : Real.Angle))
      (x := (p, q)) hd.continuousAt
  have hc := continuousAt_subtype_val.comp
    (f := fun t : Circle × Circle => AddCircle.equivIco (2 * Real.pi) 0
      (((t.2 : ℂ).arg : Real.Angle) - ((t.1 : ℂ).arg : Real.Angle)))
    (x := (p, q)) hi
  simpa only [Function.comp_def, angleDiff_eq_equivIco] using hc

theorem arg_directionCircle (v : Plane) :
    (directionCircle v : ℂ).arg = (complexOfPlane v).arg :=
  Circle.arg_exp (Complex.neg_pi_lt_arg _) (Complex.arg_le_pi _)

theorem argCCW_directionCircle_iff {a b c : Plane} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) :
    ArgCCW (directionCircle a) (directionCircle b) (directionCircle c) ↔
      ArgCCW (complexOfPlane a) (complexOfPlane b) (complexOfPlane c) := by
  have hn {v : Plane} (hv : v ≠ 0) : complexOfPlane v ≠ 0 :=
    fun he => hv (complexOfPlane.injective (he.trans complexOfPlane.map_zero.symm))
  rw [ArgCCW, ArgCCW, and_iff_right (directionCircle a).coe_ne_zero,
    and_iff_right (directionCircle b).coe_ne_zero,
    and_iff_right (directionCircle c).coe_ne_zero,
    and_iff_right (hn ha), and_iff_right (hn hb), and_iff_right (hn hc)]
  simp only [arg_directionCircle]


theorem isOpen_argCCW_plane : IsOpen {t : (Plane × Plane) × Plane |
    ArgCCW (complexOfPlane t.1.2) (complexOfPlane t.2) (complexOfPlane t.1.1)} := by
  rw [isOpen_iff_mem_nhds]
  rintro ⟨⟨a, b⟩, c⟩ h
  have hn {v : Plane} (hv : complexOfPlane v ≠ 0) : v ≠ 0 := by
    intro he
    exact hv (by rw [he, map_zero])
  have hb := hn h.1
  have hc := hn h.2.1
  have ha := hn h.2.2.1
  have h' := (argCCW_directionCircle_iff hb hc ha).mpr h
  have hbc : directionCircle c ≠ directionCircle b := by
    intro he
    have hh := (argCCW_iff_angleDiff.mp h').1
    simp only [he, Circle.angleDiff, le_refl, ↓reduceIte, sub_self, lt_self_iff_false] at hh
  have hba : directionCircle a ≠ directionCircle b := by
    intro he
    have hh := argCCW_iff_angleDiff.mp h'
    have hz : Circle.angleDiff (directionCircle b) (directionCircle a) = 0 := by
      simp only [he, Circle.angleDiff, le_refl, ↓reduceIte, sub_self]
    linarith only [hh.1, hh.2, hz]
  have hA : ContinuousAt (fun t : (Plane × Plane) × Plane => directionCircle t.1.1)
      ((a, b), c) := (continuousAt_directionCircle ha).comp
        (f := fun t : (Plane × Plane) × Plane => t.1.1) (x := ((a, b), c))
        (continuous_fst.comp continuous_fst).continuousAt
  have hB : ContinuousAt (fun t : (Plane × Plane) × Plane => directionCircle t.1.2)
      ((a, b), c) := (continuousAt_directionCircle hb).comp
        (f := fun t : (Plane × Plane) × Plane => t.1.2) (x := ((a, b), c))
        (continuous_snd.comp continuous_fst).continuousAt
  have hC : ContinuousAt (fun t : (Plane × Plane) × Plane => directionCircle t.2)
      ((a, b), c) := (continuousAt_directionCircle hc).comp (f := fun t : (Plane × Plane) × Plane => t.2)
        (x := ((a, b), c)) continuous_snd.continuousAt
  have hBC := (continuousAt_angleDiff_pair hbc).comp
    (f := fun t : (Plane × Plane) × Plane => (directionCircle t.1.2, directionCircle t.2))
    (x := ((a, b), c)) (hB.prodMk hC)
  have hBA := (continuousAt_angleDiff_pair hba).comp
    (f := fun t : (Plane × Plane) × Plane => (directionCircle t.1.2, directionCircle t.1.1))
    (x := ((a, b), c)) (hB.prodMk hA)
  have hlt := hBC.eventually_lt hBA (argCCW_iff_angleDiff.mp h').2
  have hpos := hBC.eventually (lt_mem_nhds (argCCW_iff_angleDiff.mp h').1)
  have hna : ∀ᶠ t : (Plane × Plane) × Plane in 𝓝 ((a, b), c), t.1.1 ≠ 0 :=
    ((continuous_fst.comp continuous_fst).continuousAt :
      ContinuousAt (fun t : (Plane × Plane) × Plane => t.1.1) ((a, b), c)).eventually
      (isClosed_singleton.isOpen_compl.mem_nhds ha)
  have hnb : ∀ᶠ t : (Plane × Plane) × Plane in 𝓝 ((a, b), c), t.1.2 ≠ 0 :=
    ((continuous_snd.comp continuous_fst).continuousAt :
      ContinuousAt (fun t : (Plane × Plane) × Plane => t.1.2) ((a, b), c)).eventually
      (isClosed_singleton.isOpen_compl.mem_nhds hb)
  have hnc : ∀ᶠ t : (Plane × Plane) × Plane in 𝓝 ((a, b), c), t.2 ≠ 0 :=
    (continuous_snd.continuousAt :
      ContinuousAt (fun t : (Plane × Plane) × Plane => t.2) ((a, b), c)).eventually
      (isClosed_singleton.isOpen_compl.mem_nhds hc)
  filter_upwards [hlt, hpos, hna, hnb, hnc]
    with t ht hp hta htb htc
  exact (argCCW_directionCircle_iff htb htc hta).mp (argCCW_iff_angleDiff.mpr ⟨hp, ht⟩)

theorem ray_tendsto_dir {ω : Config} (hω : IsMetricConfig ω) {x : ℤ × ℤ}
    {g : ℕ → ℤ × ℤ} (hg : g ∈ rays ω x) :
    Tendsto (fun n => unitDir (g n)) atTop (𝓝ˢ (dir g)) := by
  have hs : ∀ᶠ n in atTop, unitDir (g n) ∈ Metric.sphere (0 : Plane) 1 := by
    filter_upwards [(Glue.isRay_planar hω.1 hg.2).tendsto_cofinite.eventually
      (eventually_cofinite_ne 0)] with n hn
    exact mem_sphere_zero_iff_norm.mpr (R418.Sector.norm_unitDir hn)
  exact (isCompact_sphere (0 : Plane) 1).tendsto_nhdsSet_of_mapClusterPt hs
    (fun u hu hcl => ⟨mem_sphere_zero_iff_norm.mp hu, hcl⟩)

theorem exists_ball_product {A : Set (Plane × Plane)} (hAc : IsCompact A)
    {c : Plane} {T : Set ((Plane × Plane) × Plane)} (hT : IsOpen T)
    (hsub : A ×ˢ {c} ⊆ T) :
    ∃ ε > 0, ∃ U : Set (Plane × Plane), IsOpen U ∧ A ⊆ U ∧
      U ×ˢ Metric.ball c ε ⊆ T := by
  obtain ⟨U, V, hUo, hVo, hAU, hcV, hUV⟩ :=
    generalized_tube_lemma hAc isCompact_singleton hT hsub
  obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.mp hVo c (hcV (mem_singleton c))
  exact ⟨ε, hε, U, hUo, hAU, fun t ht => hUV ⟨ht.1, hεV ht.2⟩⟩

/-- A strict separation of two compact direction sets persists on neighborhoods. -/
theorem exists_separated_sets {A B : Set Plane} (hAc : IsCompact A) (hBc : IsCompact B)
    {c : Plane}
    (hsep : ∀ u ∈ A, ∀ v ∈ B,
      ArgCCW (complexOfPlane v) (complexOfPlane c) (complexOfPlane u)) :
    ∃ ε > 0, ∃ U : Set (Plane × Plane), IsOpen U ∧ A ×ˢ B ⊆ U ∧
      ∀ uv ∈ U, ∀ d ∈ Metric.ball c ε,
        ArgCCW (complexOfPlane uv.2) (complexOfPlane d) (complexOfPlane uv.1) := by
  let T : Set ((Plane × Plane) × Plane) := {t |
    ArgCCW (complexOfPlane t.1.2) (complexOfPlane t.2) (complexOfPlane t.1.1)}
  have hT : IsOpen T := isOpen_argCCW_plane
  have hsub : (A ×ˢ B) ×ˢ {c} ⊆ T := by
    intro t ht
    have he : t.2 = c := ht.2
    change ArgCCW (complexOfPlane t.1.2) (complexOfPlane t.2) (complexOfPlane t.1.1)
    exact he.symm ▸ hsep _ ht.1.1 _ ht.1.2
  obtain ⟨ε, hε, U, hUo, hUV, hUT⟩ := exists_ball_product (hAc.prod hBc) hT hsub
  exact ⟨ε, hε, U, hUo, hUV, fun uv huv d hd => hUT (a := (uv, d)) ⟨huv, hd⟩⟩

theorem eventually_pair_in_open {ω : Config} (hω : IsMetricConfig ω)
    {x : ℤ × ℤ} {a b : ℕ → ℤ × ℤ} (ha : a ∈ rays ω x) (hb : b ∈ rays ω x)
    {U : Set (Plane × Plane)} (hUo : IsOpen U) (hUV : dir a ×ˢ dir b ⊆ U) :
    ∃ K : ℕ, ∀ i ≥ K, ∀ j ≥ K, (unitDir (a i), unitDir (b j)) ∈ U := by
  have huv : ∀ᶠ k in atTop ×ˢ atTop,
      (unitDir (a k.1), unitDir (b k.2)) ∈ U :=
    by
    have hmem : U ∈ 𝓝ˢ (dir a ×ˢ dir b) := hUo.mem_nhdsSet.mpr hUV
    rw [(isCompact_dir a).nhdsSet_prod_eq (isCompact_dir b)] at hmem
    exact ((ray_tendsto_dir hω ha).prodMap (ray_tendsto_dir hω hb)).eventually hmem
  rw [prod_atTop_atTop_eq] at huv
  exact eventually_atTop_prod_self'.mp huv

/-- Compactness makes a strict circular separation uniform in all three directions. -/
theorem exists_separated_neighborhood {ω : Config} (hω : IsMetricConfig ω)
    {x : ℤ × ℤ} {a b : ℕ → ℤ × ℤ} (ha : a ∈ rays ω x) (hb : b ∈ rays ω x)
    {c : Plane}
    (hsep : ∀ u ∈ dir a, ∀ v ∈ dir b,
      ArgCCW (complexOfPlane v) (complexOfPlane c) (complexOfPlane u)) :
    ∃ ε > 0, ∃ K : ℕ, ∀ i ≥ K, ∀ j ≥ K, ∀ d ∈ Metric.ball c ε,
      ArgCCW (complexOfPlane (unitDir (b j))) (complexOfPlane d)
        (complexOfPlane (unitDir (a i))) := by
  obtain ⟨ε, hε, U, hUo, hUV, hsepU⟩ := exists_separated_sets
    (isCompact_dir a) (isCompact_dir b) hsep
  obtain ⟨K, hK⟩ := eventually_pair_in_open hω ha hb hUo hUV
  exact ⟨ε, hε, K, fun i hi j hj d hd => hsepU (unitDir (a i), unitDir (b j)) (hK i hi j hj) d hd⟩

end AhlbergHoffman.A2.PartC.OuterConeArcs
