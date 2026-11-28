/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartE.Infra.Excess.UpdateBound
public import AhlbergHoffman.A2.PartA.Obligations.Variation
public import AhlbergHoffman.A2.PartD.Route.Psi.CutOrder
public import AhlbergHoffman.A2.PartB.CornerFlux.Variation
public import AhlbergHoffman.A2.PartB.CornerFlux.Direction.LevelAe
public import AhlbergHoffman.A2.PartA.CompareAuxCone
public import AhlbergHoffman.A2.PartA.Obligations.Families
public import AhlbergHoffman.A2.PartD.Obligations.EndpointFlow
public import AhlbergHoffman.A2.PartD.Route.InvariantEvents

/-!
# The cylinder interval dichotomy and the prefix past the forks

Facts used in the proof of divergence of the excess.

* `forall_cyl_endsCCW_of_mem`: if one ray `g` of the cylinder `Cyl_x(P₁)` lies strictly between two rays `L, U` from
  `x` in the circular order, and `P₁` is the prefix of neither `L` nor `U`, then every ray of the cylinder does.
* `exists_pairwise_ne_pathPrefix`, `exists_prefix_past_forks`: finitely many pairwise distinct rays from one root have
  pairwise distinct prefixes of all large lengths; this is applied to the five rays `gm, ga, gb, w, h`.
* `cyl_prefix_past_forks`: past the forks, the cylinder of the prefix of `w` is nonempty and lies in `(ga, h)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open AhlbergHoffman AhlbergHoffman.A2 AhlbergHoffman.A2.PartD

namespace AhlbergHoffman.A2.PartE

open PartB.CornerFlux

/-- A ray of the cylinder `Cyl_x(P)` has the prefix `P`. -/
private theorem cylOrder_pathPrefix_eq_of_mem_cyl {ω : Config} {x : ℤ × ℤ} {P : List (ℤ × ℤ)}
    {g : ℕ → ℤ × ℤ} (hg : g ∈ cyl ω x P) : pathPrefix g P.length = P := by
  refine List.ext_getElem (length_pathPrefix g P.length) fun i h1 h2 => ?_
  rw [getElem_pathPrefix]
  exact hg.2 i h2

/-- A ray from `x` is a ray from its own starting point. -/
private theorem cylOrder_rays_zero {ω : Config} {x : ℤ × ℤ} {g : ℕ → ℤ × ℤ} (h : g ∈ rays ω x) :
    g ∈ rays ω (g 0) := by
  have := h.1
  rw [this]
  exact h

theorem forall_cyl_endsCCW_of_mem {ω : Config} (hω : IsMetricConfig ω) {x : ℤ × ℤ}
    {L U g : ℕ → ℤ × ℤ} (hL : L ∈ rays ω x) (hU : U ∈ rays ω x) {P₁ : List (ℤ × ℤ)}
    (hg : g ∈ cyl ω x P₁) (hLgU : EndsCCW L g U) (hPL : pathPrefix L P₁.length ≠ P₁)
    (hPU : pathPrefix U P₁.length ≠ P₁) : ∀ g' ∈ cyl ω x P₁, EndsCCW L g' U := by
  intro g' hg'
  have hLU : ¬ Coalesce L U :=
    PartA.not_coalesce_of_endsCCW (Glue.isRay_planar hω.1 hL.2) (Glue.isRay_planar hω.1 hU.2) hLgU
  have hne : ∀ {R : ℕ → ℤ × ℤ}, R ∈ rays ω x → pathPrefix R P₁.length ≠ P₁ → ¬ Coalesce g' R := by
    intro R hR hPR hc
    have heq : g' = R := eq_of_coalesce_of_mem_rays hω hg'.1 hR hc
    exact hPR (heq ▸ cylOrder_pathPrefix_eq_of_mem_cyl hg')
  have hg'L : ¬ Coalesce L g' := fun hc => hne hL hPL (PartA.coalesce_symmetric hc)
  have hg'U : ¬ Coalesce g' U := hne hU hPU
  rcases PartA.endsCCW_or_endsCCW hω (cylOrder_rays_zero hL)
      (cylOrder_rays_zero hg'.1) (cylOrder_rays_zero hU) hg'L hg'U hLU with h | h
  · exact h
  · exfalso
    have hUcyl : U ∈ cyl ω x P₁ :=
      mem_cyl_of_endsLE hω hL (fun he => hPL he.symm) hg hg' hU (Or.inr (Or.inr hLgU))
        (Or.inr (Or.inr h))
    exact hPU (cylOrder_pathPrefix_eq_of_mem_cyl hUcyl)

theorem exists_pairwise_ne_pathPrefix {x : ℤ × ℤ} {rs : List (ℕ → ℤ × ℤ)}
    (h0 : ∀ g ∈ rs, g 0 = x) (hne : rs.Pairwise (· ≠ ·)) :
    ∃ M : ℕ, ∀ m ≥ M, (rs.map fun g => pathPrefix g m).Pairwise (· ≠ ·) := by
  have two : ∀ g g' : ℕ → ℤ × ℤ, g 0 = x → g' 0 = x → g ≠ g' → ∃ M, ∀ m ≥ M,
      pathPrefix g m ≠ pathPrefix g' m := by
    intro g g' hg hg' hne
    obtain ⟨k, hk⟩ := Function.ne_iff.1 hne
    have hk0 : k ≠ 0 := by rintro rfl; exact hk (by rw [hg, hg'])
    refine ⟨k, fun m hm he => hk ?_⟩
    have hlen : k - 1 < (pathPrefix g m).length := by simp; omega
    have := congrArg (fun l => l[k - 1]?) he
    simp [pathPrefix] at this
    have hkm : k - 1 < m := by omega
    simp [hkm] at this
    rwa [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hk0)] at this
  have hfold : ∀ (l : List (ℕ → ℤ × ℤ)) (f : (ℕ → ℤ × ℤ) → ℕ) (g' : ℕ → ℤ × ℤ), g' ∈ l →
      f g' ≤ (l.map f).foldr max 0 := by
    intro l f g' h
    induction l with
    | nil => simp at h
    | cons r l ih =>
      simp only [List.map_cons, List.foldr_cons]
      rcases List.mem_cons.1 h with rfl | h'
      · exact le_max_left _ _
      · exact le_trans (ih h') (le_max_right _ _)
  induction rs with
  | nil => exact ⟨0, fun m _ => List.Pairwise.nil⟩
  | cons g rs ih =>
    obtain ⟨hgrs, hrs⟩ := List.pairwise_cons.1 hne
    obtain ⟨M₁, hM₁⟩ := ih (fun g' hg' => h0 g' (List.mem_cons_of_mem _ hg')) hrs
    have hall : ∀ g' ∈ rs, ∃ M, ∀ m ≥ M, pathPrefix g m ≠ pathPrefix g' m := fun g' hg' =>
      two g g' (h0 g (List.mem_cons_self ..)) (h0 g' (List.mem_cons_of_mem _ hg')) (hgrs g' hg')
    choose! Mf hMf using hall
    refine ⟨M₁ ⊔ (rs.map Mf).foldr max 0, fun m hm => ?_⟩
    rw [List.map_cons, List.pairwise_cons]
    refine ⟨?_, hM₁ m (le_trans (le_max_left _ _) hm)⟩
    intro l hl
    obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hl
    refine hMf g' hg' m ?_
    have : Mf g' ≤ (rs.map Mf).foldr max 0 := hfold rs Mf g' hg'
    exact le_trans this (le_trans (le_max_right _ _) hm)

theorem exists_prefix_past_forks {x : ℤ × ℤ} {gm ga gb h w : ℕ → ℤ × ℤ}
    (hgm : gm 0 = x) (hga : ga 0 = x) (hgb : gb 0 = x) (hh : h 0 = x) (hw : w 0 = x)
    (hcyc : EndsCCW ga gb gm) (hhb : EndsCCW ga h gb) (hwh : EndsCCW ga w h) :
    ∃ m₀ : ℕ, [pathPrefix gm m₀, pathPrefix ga m₀, pathPrefix gb m₀, pathPrefix w m₀,
      pathPrefix h m₀].Pairwise (· ≠ ·) := by
  have hwb : EndsCCW ga w gb := PartA.endsCCW_trans hwh hhb
  have hhm : EndsCCW ga h gm := PartA.endsCCW_trans hhb hcyc
  have hwm : EndsCCW ga w gm := PartA.endsCCW_trans hwb hcyc
  have c1 := PartA.endsCCW_pairwise_ne hcyc
  have c2 := PartA.endsCCW_pairwise_ne hhb
  have c3 := PartA.endsCCW_pairwise_ne hwh
  have c4 := PartA.endsCCW_pairwise_ne hwb
  have c5 := PartA.endsCCW_pairwise_ne hhm
  have c6 := PartA.endsCCW_pairwise_ne hwm
  obtain ⟨M, hM⟩ := exists_pairwise_ne_pathPrefix (x := x) (rs := [gm, ga, gb, w, h])
    (by intro g hg; simp at hg; rcases hg with rfl | rfl | rfl | rfl | rfl <;> assumption)
    (by
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, List.Pairwise.nil, and_true]
      exact ⟨⟨c1.2.2.symm, c1.2.1.symm, c6.2.1.symm, c5.2.1.symm⟩,
        ⟨c1.1, c3.1, c3.2.2⟩, ⟨c4.2.1.symm, c2.2.1.symm⟩, ⟨c3.2.1, fun _ h => h.elim⟩⟩)
  exact ⟨M, by simpa using hM M le_rfl⟩

theorem cyl_prefix_past_forks {ω : Config} (hω : IsMetricConfig ω) {x : ℤ × ℤ}
    {gm ga gb h w : ℕ → ℤ × ℤ} (hga : ga ∈ rays ω x) (hh : h ∈ rays ω x) (hw : w ∈ rays ω x)
    (hhb : EndsCCW ga h gb) (hwh : EndsCCW ga w h) {m₀ : ℕ}
    (hfork : [pathPrefix gm m₀, pathPrefix ga m₀, pathPrefix gb m₀, pathPrefix w m₀,
      pathPrefix h m₀].Pairwise (· ≠ ·)) :
    [pathPrefix gm (pathPrefix w m₀).length, pathPrefix ga (pathPrefix w m₀).length,
        pathPrefix gb (pathPrefix w m₀).length, pathPrefix w m₀].Pairwise (· ≠ ·) ∧
      (cyl ω x (pathPrefix w m₀)).Nonempty ∧
      ∀ ρ ∈ cyl ω x (pathPrefix w m₀), EndsCCW ga ρ h ∧ EndsCCW ga ρ gb := by
  have hlen : (pathPrefix w m₀).length = m₀ := length_pathPrefix w m₀
  rw [hlen]
  have hsub : [pathPrefix gm m₀, pathPrefix ga m₀, pathPrefix gb m₀, pathPrefix w m₀].Sublist
      [pathPrefix gm m₀, pathPrefix ga m₀, pathPrefix gb m₀, pathPrefix w m₀, pathPrefix h m₀] := by
    simp
  have hwcyl : w ∈ cyl ω x (pathPrefix w m₀) := mem_cyl_pathPrefix hw m₀
  have hpa : pathPrefix ga m₀ ≠ pathPrefix w m₀ := by
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hfork
    exact hfork.2.1.2.1
  have hph : pathPrefix w m₀ ≠ pathPrefix h m₀ := by
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hfork
    exact hfork.2.2.2.1
  refine ⟨hfork.sublist hsub, ⟨w, hwcyl⟩, fun ρ hρ => ?_⟩
  have h1 : EndsCCW ga ρ h :=
    forall_cyl_endsCCW_of_mem hω hga hh hwcyl hwh (by rw [hlen]; exact hpa)
      (by rw [hlen]; exact fun he => hph he.symm) ρ hρ
  exact ⟨h1, PartA.endsCCW_trans h1 hhb⟩

end AhlbergHoffman.A2.PartE
