/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartE.Infra.Trajectory
public import AhlbergHoffman.A2.PartE.Infra.Planar.PocketDefs
public import AhlbergHoffman.A2.PartE.Infra.Planar.Pocket
public import AhlbergHoffman.A2.PartE.Infra.Planar.Sides
public import AhlbergHoffman.A2.PartE.Infra.Planar.Cone
public import AhlbergHoffman.A2.PartE.Infra.Planar.TrapLeaves
public import AhlbergHoffman.A2.PartB.LateAux.Curve.EndSides
public import AhlbergHoffman.A2.PartB.IdealAux.BracketLimit
public import AhlbergHoffman.A2.PartA.CyclicOrderAuxPlanar
public import AhlbergHoffman.Statements.Dir

/-!
# The end order of the pocket

Planar facts used for the pocket argument in the crossing system.

* `endsCCW_iff_eventually_pocketLineOfRays`: for a ray `c` eventually off the two rays `gp`, `gm`,
  the end order of `gp, gm, c` is the eventual left side of the pocket line, and that of `gp, c, gm` is its
  eventual right side;
* `pocket_endsCCW`: the pocket order at one index of a level line.
-/

@[expose] public section

open Filter Set SimpleGraph

open scoped Topology

namespace AhlbergHoffman.A2.PartE

open AhlbergHoffman.Planar
open AhlbergHoffman.A2.PartB.CornerFlux

variable {gp gm c : ℕ → ℤ × ℤ}

variable {ℓ : ℤ → ℤ × ℤ} {ι : ℤ → Fin 4} {H : Set (ℤ × ℤ)}

private theorem pocketOrder_pocketRay_zero (gp gm : ℕ → ℤ × ℤ) : pocketRay gp gm 0 = gp 0 := by
  simp [pocketRay]

private theorem pocketOrder_pocketRay_succ (gp gm : ℕ → ℤ × ℤ) (k : ℕ) :
    pocketRay gp gm (k + 1) = gm k := by
  simp [pocketRay]

private theorem pocketOrder_range_pocketRay_subset (gp gm : ℕ → ℤ × ℤ) :
    Set.range (pocketRay gp gm) ⊆ Set.range gp ∪ Set.range gm := by
  rintro _ ⟨n, rfl⟩
  cases n with
  | zero => exact Or.inl ⟨0, (pocketOrder_pocketRay_zero gp gm).symm⟩
  | succ n => exact Or.inr ⟨n, (pocketOrder_pocketRay_succ gp gm n).symm⟩

/-- Reversing the order of two rays reverses the line they form. -/
private theorem pocketOrder_lineOfRays_swap {a b : ℕ → ℤ × ℤ} (h0 : a 0 = b 0) (hne : a ≠ b)
    (n : ℤ) : lineOfRays b a n = lineOfRays a b (-n) := by
  by_cases hn : 0 ≤ n
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    rw [lineOfRays_natCast, lineOfRays_neg' h0 hne, splitIndex_comm h0 hne]
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -n by omega)
    have he : n = -(k : ℤ) := by omega
    rw [he, lineOfRays_neg' h0.symm hne.symm, neg_neg, lineOfRays_natCast,
      splitIndex_comm h0 hne]

/-- For a ray `c` eventually off the pocket rays, the end order of `gp, gm, c` is the eventual left
side of the pocket line and that of `gp, c, gm` its eventual right side. -/
theorem endsCCW_iff_eventually_pocketLineOfRays (hgp : Planar.IsRay squareLattice gp)
    (hgm : Planar.IsRay squareLattice gm) (hadj : squareLattice.Adj (gp 0) (gm 0))
    (hdisj : Disjoint (Set.range gp) (Set.range gm)) (hc : Planar.IsRay squareLattice c)
    (hoff : ∀ᶠ n in atTop, c n ∉ Set.range gp ∪ Set.range gm) :
    (EndsCCW gp gm c ↔ ∀ᶠ n in atTop, IsLeftOf (pocketLineOfRays gp gm) (c n)) ∧
      (EndsCCW gp c gm ↔ ∀ᶠ n in atTop, IsRightOf (pocketLineOfRays gp gm) (c n)) := by
  obtain ⟨hpr, htree, hne, -, hco⟩ := pocketRay_facts hgp hgm hadj hdisj
  have h0 : pocketRay gp gm 0 = gp 0 := pocketOrder_pocketRay_zero gp gm
  have hco' : Coalesce gm (pocketRay gp gm) := by
    obtain ⟨i, j, h⟩ := hco
    exact ⟨j, i, fun k => (h k).symm⟩
  have hoff1 : ∀ᶠ n in atTop, c n ∉ Set.range gp ∪ Set.range (pocketRay gp gm) := by
    filter_upwards [hoff] with n hn h
    exact hn (h.elim Or.inl fun h' => pocketOrder_range_pocketRay_subset gp gm h')
  refine ⟨?_, ?_⟩
  · have hoff2 : ∀ᶠ n in atTop, c n ∉ Set.range (pocketRay gp gm) ∪ Set.range gp := by
      filter_upwards [hoff1] with n hn h
      exact hn h.symm
    have key := PartB.Late.endsCCW_iff_eventually_isRightOf_of_eventually_disjoint hpr hgp hc
      h0.symm (PartA.treeLike_symm htree) hne.symm hoff2
    have e : ∀ z, IsRightOf (lineOfRays (pocketRay gp gm) gp) z ↔
        IsLeftOf (pocketLineOfRays gp gm) z := fun z => by
      have e1 : lineOfRays (pocketRay gp gm) gp = fun n => pocketLineOfRays gp gm (-n) :=
        funext fun n => pocketOrder_lineOfRays_swap h0.symm hne n
      rw [e1]
      exact isRightOf_neg_iff
    have e3 : EndsCCW gp gm c ↔ EndsCCW (pocketRay gp gm) c gp :=
      ⟨fun h => (PartB.Ideal.endsCCW_congr_snd hco' h).rotate, fun h =>
        PartB.Ideal.endsCCW_congr_snd hco h.rotate.rotate⟩
    rw [e3, key]
    exact ⟨fun h => h.mono fun n hn => (e _).1 hn, fun h => h.mono fun n hn => (e _).2 hn⟩
  · have key := PartB.Late.endsCCW_iff_eventually_isRightOf_of_eventually_disjoint hgp hpr hc
      h0 htree hne hoff1
    have e3 : EndsCCW gp c gm ↔ EndsCCW gp c (pocketRay gp gm) :=
      ⟨PartB.Ideal.endsCCW_congr_thd hco', PartB.Ideal.endsCCW_congr_thd hco⟩
    exact e3.trans key

/-- The pocket order at the crossed edge `m` of a level line. Let `gp`, `gm` be the rays from the low
and high ends of the crossed edge `m`, each with the single cluster direction `u`, let `Gna` be a ray avoiding
`u` with `Gb, Gna, Ga` in cyclic order, and let `Ga` be strictly between `gp` and `Gb` and between `gm` and
`Gb`. Then `gp, gm, Gna`, `Ga, gp, gm` and `gp, gm, Gb` are in cyclic order, and `Ga` is eventually on the
left of the pocket line. -/
theorem pocket_endsCCW (hL : IsLevelLine ℓ ι H) {m : ℤ}
    (hgp : Planar.IsRay squareLattice gp) (hgm : Planar.IsRay squareLattice gm)
    (hgp0 : gp 0 = (Separation.dualEdge ℓ ι m).2) (hgm0 : gm 0 = (Separation.dualEdge ℓ ι m).1)
    (hgpH : ∀ j, gp j ∉ H) (hgmH : ∀ j, gm j ∈ H)
    {u : Plane} (hu : ‖u‖ = 1) (hdp : dir gp ⊆ {u}) (hdm : dir gm ⊆ {u})
    (hfwd : Tendsto (fun k : ℕ => ℓ (m + 1 + k)) atTop cofinite)
    (hfwdu : u ∉ dir (fun k : ℕ => ℓ (m + 1 + k)))
    {Ga Gb Gna : ℕ → ℤ × ℤ} (hGna : Planar.IsRay squareLattice Gna) (hGnau : u ∉ dir Gna)
    (hGa : Planar.IsRay squareLattice Ga) (hGaoff : ∀ᶠ n in atTop, Ga n ∉ Set.range gp ∪ Set.range gm)
    (hcyc : EndsCCW Gb Gna Ga) (hpo : EndsCCW Ga gp Gb) (hmo : EndsCCW Ga gm Gb) :
    EndsCCW gp gm Gna ∧ EndsCCW Ga gp gm ∧ EndsCCW gp gm Gb ∧
      ∀ᶠ n in atTop, IsLeftOf (pocketLineOfRays gp gm) (Ga n) := by
  have hadj := sidesPolygon_adj hgp0 hgm0
  have hdisj := sidesPolygon_disjoint hgpH hgmH
  obtain ⟨hline, hneg, -, hrange⟩ := pocketLineOfRays_facts hgp hgm hadj hdisj
  obtain ⟨-, -, -, hsplit, -⟩ := pocketRay_facts hgp hgm hadj hdisj
  have hlo : dir (fun n : ℕ => pocketLineOfRays gp gm (-(n : ℤ))) ⊆ {u} := by
    have e : (fun n : ℕ => pocketLineOfRays gp gm (-(n : ℤ))) = gp := funext hneg
    rw [e]
    exact hdp
  have hhi : dir (fun n : ℕ => pocketLineOfRays gp gm (n : ℤ)) ⊆ {u} := by
    have e : (fun n : ℕ => pocketLineOfRays gp gm (n : ℤ)) = pocketRay gp gm := by
      funext n
      unfold pocketLineOfRays
      rw [lineOfRays_natCast, hsplit, zero_add]
    rw [e, dir_pocketRay]
    exact hdm
  have hzl : ∀ᶠ k : ℕ in atTop, IsLeftOf (pocketLineOfRays gp gm) (ℓ (m + 1 + k)) := by
    filter_upwards [eventually_notMem_range_of_dir hdp hfwd hfwdu,
      eventually_notMem_range_of_dir hdm hfwd hfwdu] with k h1 h2
    have hnot : ℓ (m + 1 + k) ∉ Set.range (pocketLineOfRays gp gm) := by
      rw [hrange]
      exact fun h => h.elim h1 h2
    exact (pocketLineOfRays_sides hL hgp hgm hgp0 hgm0 hgpH hgmH (k := m + 1 + k)
      (z := ℓ (m + 1 + k)) ⟨0, by simp [Contour.corner]⟩ hnot).2 (by omega)
  have hGnaT : Tendsto Gna atTop cofinite := by
    rw [← Nat.cofinite_eq_atTop]
    exact hGna.injective.tendsto_cofinite
  have hGnal := eventually_isLeftOf_of_notMem_dir hline hu hlo hhi hfwd hfwdu hzl hGnaT hGnau
  have hGnaoff : ∀ᶠ n in atTop, Gna n ∉ Set.range gp ∪ Set.range gm := by
    filter_upwards [eventually_notMem_range_of_dir hdp hGnaT hGnau,
      eventually_notMem_range_of_dir hdm hGnaT hGnau] with n h1 h2
    exact fun h => h.elim h1 h2
  have h1 : EndsCCW gp gm Gna :=
    ((endsCCW_iff_eventually_pocketLineOfRays hgp hgm hadj hdisj hGna hGnaoff).1).2 hGnal
  obtain ⟨h2, h3, h4⟩ := endsCCW_pocket_order h1 hpo hmo hcyc
  exact ⟨h1, h2, h3,
    ((endsCCW_iff_eventually_pocketLineOfRays hgp hgm hadj hdisj hGa hGaoff).1).1 h4⟩

end AhlbergHoffman.A2.PartE
