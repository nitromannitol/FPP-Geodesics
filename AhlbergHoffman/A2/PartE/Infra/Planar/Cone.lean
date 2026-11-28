/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Infra.Planar
public import AhlbergHoffman.A2.PartE.Infra.Planar.ConeRotation

/-!
# The left side of a line with one end direction

Planar facts used for the pocket argument in the contour bigeodesic theorem ("the pocket is thin at infinity").

* `exists_isLeftOf_of_slopeCone_of_ref`: a line whose two ends are eventually in one slope cone has
  every remote point outside the cone on its left, provided arbitrarily remote points outside the
  cone on its left exist (`exists_isLeftOf_of_slopeCone` with the end-order hypothesis replaced by
  a reference sequence);
* `eventually_notMem_nhds_of_notMem_dir`: a direction that is not a cluster direction of `z` has a
  neighbourhood eventually avoided by the normalized points of `z`;
* `eventually_isLeftOf_of_notMem_dir`: if both ends of a line have only the direction `u`, and one
  path to infinity avoiding `u` is eventually on the left, then so is every path to infinity
  avoiding `u`;
* `eventually_notMem_range_of_dir`: a path to infinity avoiding the direction `u` eventually
  leaves the range of any path whose only cluster direction is `u`.
-/

@[expose] public section

open Filter Set

open scoped Topology

namespace AhlbergHoffman.A2.PartE

open AhlbergHoffman AhlbergHoffman.Planar

variable {c : ℕ → ℤ × ℤ}

/-- Reversing a line gives a line. -/
private lemma cone_isLine_neg {Λ : ℤ → ℤ × ℤ} (hΛ : IsLine squareLattice Λ) :
    IsLine squareLattice (fun n => Λ (-n)) where
  adj n := by
    have := (hΛ.adj (-(n + 1))).symm
    rwa [show -(n + 1) + 1 = -n by ring] at this
  injective a b h := neg_inj.1 (hΛ.injective h)

/-- A line whose ends lie in a slope cone, with a reference sequence of far points on its left
outside the cone, has every remote point outside the cone on its left. -/
theorem exists_isLeftOf_of_slopeCone_of_ref {Λ : ℤ → ℤ × ℤ} (hΛ : IsLine squareLattice Λ)
    {θ₁ θ₂ : ℝ} (hlo : ∀ᶠ n in atBot, Λ n ∈ slopeCone θ₁ θ₂)
    (hhi : ∀ᶠ n in atTop, Λ n ∈ slopeCone θ₁ θ₂)
    (href : ∀ R : ℤ, ∃ z : ℤ × ℤ, R ≤ |z.1| + |z.2| ∧ z ∉ slopeCone θ₁ θ₂ ∧ IsLeftOf Λ z) :
    ∃ R : ℤ, ∀ z : ℤ × ℤ, R ≤ |z.1| + |z.2| → z ∉ slopeCone θ₁ θ₂ → IsLeftOf Λ z := by
  have hlo' : ∀ᶠ n : ℕ in atTop, Λ (-(n : ℤ)) ∈ slopeCone θ₁ θ₂ :=
    (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop).eventually hlo
  have hhi' : ∀ᶠ n : ℕ in atTop, Λ (n : ℤ) ∈ slopeCone θ₁ θ₂ :=
    tendsto_natCast_atTop_atTop.eventually hhi
  have hloT : Tendsto (fun n : ℕ => (Λ (-(n : ℤ))).1) atTop atTop :=
    tendsto_fst_of_eventually_mem_slopeCone (g := fun n : ℕ => Λ (-(n : ℤ)))
      (fun x y h => by have := hΛ.injective h; omega) hlo'
  have hhiT : Tendsto (fun n : ℕ => (Λ (n : ℤ)).1) atTop atTop :=
    tendsto_fst_of_eventually_mem_slopeCone (g := fun n : ℕ => Λ (n : ℤ))
      (fun x y h => by have := hΛ.injective h; omega) hhi'
  have hc : ColumnFinite Λ := columnFinite_of_tendsto hloT hhiT
  have hdisj : ∃ n₀ : ℕ, ∀ i j : ℕ, n₀ ≤ i → n₀ ≤ j → Λ (-(i : ℤ)) ≠ Λ (j : ℤ) := by
    refine ⟨1, fun i j hi hj h => ?_⟩
    have := hΛ.injective h
    omega
  rcases eventuallyBelow_or_eventuallyBelow (f := fun n : ℕ => Λ (-(n : ℤ)))
      (g := fun n : ℕ => Λ (n : ℤ))
      (fun n => by push_cast; exact (cone_isLine_neg hΛ).adj (n : ℤ)) (fun n => hΛ.adj n)
      hloT hhiT hdisj with hord | hord
  · exact exists_isLeftOf_of_slopeCone hΛ hlo hhi hord
  · exfalso
    have hΛ' := cone_isLine_neg hΛ
    have hlo2 : ∀ᶠ n in atBot, (fun n => Λ (-n)) n ∈ slopeCone θ₁ θ₂ :=
      tendsto_neg_atBot_atTop.eventually hhi
    have hhi2 : ∀ᶠ n in atTop, (fun n => Λ (-n)) n ∈ slopeCone θ₁ θ₂ :=
      tendsto_neg_atTop_atBot.eventually hlo
    have hord' : EventuallyBelow (fun n : ℕ => (fun n => Λ (-n)) (-(n : ℤ)))
        (fun n : ℕ => (fun n => Λ (-n)) (n : ℤ)) := by
      simpa only [neg_neg] using hord
    obtain ⟨R, hR⟩ := exists_isLeftOf_of_slopeCone hΛ' hlo2 hhi2 hord'
    obtain ⟨z, hz1, hz2, hz3⟩ := href R
    have hz4 := hR z hz1 hz2
    rw [isLeftOf_neg_iff] at hz4
    exact not_isLeftOf_and_isRightOf hΛ hc z ⟨hz3, hz4⟩

/-- A direction that is not a cluster direction of `z` has a neighbourhood that the normalized
points of `z` eventually avoid. -/
theorem eventually_notMem_nhds_of_notMem_dir {z : ℕ → ℤ × ℤ} {u : Plane} (hu : ‖u‖ = 1)
    (hzu : u ∉ dir z) : ∃ V ∈ 𝓝 u, ∀ᶠ k in atTop, unitDir (z k) ∉ V := by
  by_contra h
  refine hzu ⟨hu, ?_⟩
  rw [mapClusterPt_iff_frequently]
  intro s hs
  by_contra hf
  exact h ⟨s, hs, Filter.not_frequently.1 hf⟩

/-- A path to infinity is eventually far from any bounded set. -/
private lemma cone_eventually_far {z : ℕ → ℤ × ℤ} (hz : Tendsto z atTop cofinite) (R : ℤ) :
    ∀ᶠ k in atTop, R ≤ |(z k).1| + |(z k).2| := by
  have hfin : {w : ℤ × ℤ | |w.1| + |w.2| < R}.Finite := by
    refine (Set.finite_Icc ((-R, -R) : ℤ × ℤ) (R, R)).subset ?_
    intro w hw
    simp only [mem_ofPred_eq] at hw
    have h1 := abs_nonneg w.1
    have h2 := abs_nonneg w.2
    have h3 := neg_abs_le w.1
    have h4 := le_abs_self w.1
    have h5 := neg_abs_le w.2
    have h6 := le_abs_self w.2
    simp only [Set.mem_Icc, Prod.le_def]
    omega
  filter_upwards [hz.eventually hfin.eventually_cofinite_notMem] with k hk
  exact not_lt.1 hk

private lemma cone_tendsto_cofinite_of_injective {g : ℕ → ℤ × ℤ} (hg : Function.Injective g) :
    Tendsto g atTop cofinite := by
  rw [← Nat.cofinite_eq_atTop]
  exact hg.tendsto_cofinite

private lemma cone_rot_iter_adj (j : ℕ) {x y : ℤ × ℤ} :
    squareLattice.Adj ((⇑rot90)^[j] x) ((⇑rot90)^[j] y) ↔ squareLattice.Adj x y := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', rot90_adj_iff, ih]

private lemma cone_rot_iter_absSum (j : ℕ) (z : ℤ × ℤ) :
    |((⇑rot90)^[j] z).1| + |((⇑rot90)^[j] z).2| = |z.1| + |z.2| := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', rot90_apply]
    simp only [abs_neg]
    rw [add_comm]
    exact ih

private lemma cone_isLine_rot_iter {Λ : ℤ → ℤ × ℤ} (hΛ : IsLine squareLattice Λ) (j : ℕ) :
    IsLine squareLattice ((⇑rot90)^[j] ∘ Λ) where
  adj n := (cone_rot_iter_adj j).2 (hΛ.adj n)
  injective := (rot90.injective.iterate j).comp hΛ.injective

private lemma cone_isLeftOf_rot_iter {Λ : ℤ → ℤ × ℤ} (hΛ : IsLine squareLattice Λ) (j : ℕ)
    (z : ℤ × ℤ) : IsLeftOf ((⇑rot90)^[j] ∘ Λ) ((⇑rot90)^[j] z) ↔ IsLeftOf Λ z := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have e : ((⇑rot90)^[j + 1] ∘ Λ) = rot90 ∘ ((⇑rot90)^[j] ∘ Λ) := by
      funext n
      simp only [Function.comp_apply, Function.iterate_succ_apply']
    rw [e, Function.iterate_succ_apply', isLeftOf_rot90_iff (cone_isLine_rot_iter hΛ j).adj]
    exact ih

/-- Eventually-statements along `ℕ` give eventually-statements at the forward end of `ℤ`. -/
private lemma cone_eventually_atTop_int {P : ℤ → Prop} (h : ∀ᶠ n : ℕ in atTop, P (n : ℤ)) :
    ∀ᶠ n : ℤ in atTop, P n := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  refine eventually_atTop.2 ⟨(N : ℤ), fun n hn => ?_⟩
  have := hN n.toNat (by omega)
  rwa [show ((n.toNat : ℕ) : ℤ) = n by omega] at this

/-- Eventually-statements along `ℕ` give eventually-statements at the backward end of `ℤ`. -/
private lemma cone_eventually_atBot_int {P : ℤ → Prop} (h : ∀ᶠ n : ℕ in atTop, P (-(n : ℤ))) :
    ∀ᶠ n : ℤ in atBot, P n := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  refine eventually_atBot.2 ⟨-(N : ℤ), fun n hn => ?_⟩
  have := hN (-n).toNat (by omega)
  rwa [show -(((-n).toNat : ℕ) : ℤ) = n by omega] at this

/-- **Sides at infinity for a line with one end direction.** If both ends of a line have only the
direction `u` as cluster direction, and a path to infinity avoiding `u` is eventually on the left
of the line, then so is every path to infinity avoiding `u`. -/
theorem eventually_isLeftOf_of_notMem_dir {Λ : ℤ → ℤ × ℤ} (hΛ : IsLine squareLattice Λ)
    {u : Plane} (hu : ‖u‖ = 1)
    (hlo : dir (fun n : ℕ => Λ (-(n : ℤ))) ⊆ {u}) (hhi : dir (fun n : ℕ => Λ n) ⊆ {u})
    {z : ℕ → ℤ × ℤ} (hz : Tendsto z atTop cofinite) (hzu : u ∉ dir z)
    (hzl : ∀ᶠ k in atTop, IsLeftOf Λ (z k))
    (hc : Tendsto c atTop cofinite) (hcu : u ∉ dir c) :
    ∀ᶠ n in atTop, IsLeftOf Λ (c n) := by
  obtain ⟨Vz, hVz, hz'⟩ := eventually_notMem_nhds_of_notMem_dir hu hzu
  obtain ⟨Vc, hVc, hc'⟩ := eventually_notMem_nhds_of_notMem_dir hu hcu
  obtain ⟨j, θ₁, θ₂, hcone, hback⟩ := exists_rotation_slopeCone hu (inter_mem hVz hVc)
  have hΛ' := cone_isLine_rot_iter hΛ j
  have hlo1 := hcone (fun n : ℕ => Λ (-(n : ℤ))) (cone_tendsto_cofinite_of_injective
    (fun x y h => by have := hΛ.injective h; omega)) hlo
  have hhi1 := hcone (fun n : ℕ => Λ (n : ℤ)) (cone_tendsto_cofinite_of_injective
    (fun x y h => by have := hΛ.injective h; omega)) hhi
  have hlo2 : ∀ᶠ n in atBot, ((⇑rot90)^[j] ∘ Λ) n ∈ slopeCone θ₁ θ₂ :=
    cone_eventually_atBot_int (P := fun n => ((⇑rot90)^[j] ∘ Λ) n ∈ slopeCone θ₁ θ₂) hlo1
  have hhi2 : ∀ᶠ n in atTop, ((⇑rot90)^[j] ∘ Λ) n ∈ slopeCone θ₁ θ₂ :=
    cone_eventually_atTop_int (P := fun n => ((⇑rot90)^[j] ∘ Λ) n ∈ slopeCone θ₁ θ₂) hhi1
  have href : ∀ R : ℤ, ∃ w : ℤ × ℤ, R ≤ |w.1| + |w.2| ∧ w ∉ slopeCone θ₁ θ₂ ∧
      IsLeftOf ((⇑rot90)^[j] ∘ Λ) w := by
    intro R
    obtain ⟨k, hk1, hk2, hk3⟩ := ((cone_eventually_far hz R).and (hz'.and hzl)).exists
    refine ⟨(⇑rot90)^[j] (z k), ?_, fun hmem => hk2 (hback _ hmem).1, ?_⟩
    · rw [cone_rot_iter_absSum]; exact hk1
    · exact (cone_isLeftOf_rot_iter hΛ j _).2 hk3
  obtain ⟨R, hR⟩ := exists_isLeftOf_of_slopeCone_of_ref hΛ' hlo2 hhi2 href
  filter_upwards [cone_eventually_far hc R, hc'] with n h1 h2
  refine (cone_isLeftOf_rot_iter hΛ j _).1 (hR _ ?_ fun hmem => h2 (hback _ hmem).2)
  rw [cone_rot_iter_absSum]
  exact h1

/-- A path to infinity avoiding the direction `u` eventually leaves the range of a path whose only
cluster direction is `u`. -/
theorem eventually_notMem_range_of_dir {g z : ℕ → ℤ × ℤ} {u : Plane} (hgu : dir g ⊆ {u})
    (hz : Tendsto z atTop cofinite) (hzu : u ∉ dir z) :
    ∀ᶠ k in atTop, z k ∉ Set.range g := by
  by_contra hcon
  have hfreq : ∃ᶠ k in atTop, z k ∈ Set.range g :=
    (Filter.not_eventually.1 hcon).mono fun k hk => not_not.1 hk
  rw [Filter.frequently_iff_neBot] at hfreq
  set P : Set ℕ := {k | z k ∈ Set.range g} with hP
  set 𝓕 : Filter ℕ := atTop ⊓ 𝓟 P with h𝓕
  have hPev : ∀ᶠ k in 𝓕, z k ∈ Set.range g :=
    eventually_inf_principal.2 (Eventually.of_forall fun k hk => hk)
  classical
  let ν : ℕ → ℕ := fun k => if h : z k ∈ Set.range g then h.choose else 0
  have hν : ∀ k, z k ∈ Set.range g → g (ν k) = z k := by
    intro k hk
    simp only [ν, dite_eq_left hk]
    exact hk.choose_spec
  have hνtop : Tendsto ν 𝓕 atTop := by
    rw [tendsto_atTop]
    intro N
    have hS : ((Finset.range (N + 1)).image g : Set (ℤ × ℤ)).Finite := Finset.finite_toSet _
    have hnot : ∀ᶠ k in 𝓕, z k ∉ ((Finset.range (N + 1)).image g : Set (ℤ × ℤ)) :=
      (hz.eventually hS.eventually_cofinite_notMem).filter_mono inf_le_left
    filter_upwards [hPev, hnot] with k hk1 hk2
    by_contra hlt
    exact hk2 (by
      rw [← hν k hk1]
      simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio]
      exact ⟨ν k, by omega, rfl⟩)
  obtain ⟨w, hw1, -, hcl⟩ := coneRot_exists_clusterPt (𝓕 := 𝓕) (a := z)
    (hz.mono_left inf_le_left) (U := ∅) isOpen_empty (Eventually.of_forall fun _ => id)
  have hmap : Filter.map (fun k => unitDir (z k)) 𝓕 ≤
      Filter.map (fun n => unitDir (g n)) atTop := by
    have h1 : Filter.map (fun k => unitDir (z k)) 𝓕 =
        Filter.map (fun n => unitDir (g n)) (Filter.map ν 𝓕) := by
      rw [Filter.map_map]
      refine Filter.map_congr ?_
      filter_upwards [hPev] with k hk
      simp only [Function.comp_apply, hν k hk]
    rw [h1]
    exact Filter.map_mono hνtop
  have hwg : w ∈ dir g := ⟨hw1, hcl.mono hmap⟩
  have hwz : w ∈ dir z := ⟨hw1, hcl.mono (Filter.map_mono inf_le_left)⟩
  have hwu : w = u := hgu hwg
  exact hzu (hwu ▸ hwz)

end AhlbergHoffman.A2.PartE
