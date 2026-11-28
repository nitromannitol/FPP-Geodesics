/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.P4.Probability.LatticeLists
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! # A finite partition with disjoint lattice neighborhoods -/

public noncomputable section

open Set Finset

namespace AhlbergHoffman.Strict.R415.P4

/-- Equal colors force distinct centers to be farther than the prescribed
radius. The number of colors depends only on the lattice and the radius. -/
theorem lattice_finite_coloring (Λ : Submodule ℤ Plane)
    [DiscreteTopology Λ] [IsZLattice ℝ Λ] (R : ℝ) :
    ∃ q : ℕ+, ∃ col : Λ → Fin (q : ℕ),
      ∀ z w, col z = col w → ‖(w : Plane)-z‖ ≤ R → z = w := by
  classical
  obtain ⟨b⟩ := lattice_basis_two Λ
  let e := b.equivFun
  let S := (lattice_finite_norm_le Λ R).toFinset
  let M := S.sup (fun z => gridNorm (e z))
  let q := M+1
  have hq : 0 < q := Nat.succ_pos _
  have : NeZero q := ⟨hq.ne'⟩
  let κ := Fin 2 → ZMod q
  let c : Λ → κ := fun z i => (e z i : ZMod q)
  let f := Fintype.equivFin κ
  refine ⟨⟨Fintype.card κ,Fintype.card_pos⟩,fun z => f (c z), fun z w hzw hn => ?_⟩
  have hc : c z = c w := f.injective hzw
  have hs : w-z ∈ S := Set.Finite.mem_toFinset _ |>.2 (by simpa using hn)
  have hM : gridNorm (e (w-z)) ≤ M := Finset.le_sup (f := fun z => gridNorm (e z)) hs
  have he : e (w-z) = 0 := by
    funext i
    have hd : (q : ℤ) ∣ e (w-z) i := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1
      have hi := congrFun hc i
      simpa only [c, map_sub, Pi.sub_apply, Int.cast_sub, sub_eq_zero] using hi.symm
    have hcoord : (e (w-z) i).natAbs ≤ gridNorm (e (w-z)) := by
      exact Finset.single_le_sum (f := fun j => (e (w-z) j).natAbs)
        (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd
    simpa only [Int.natAbs_natCast] using
      (hcoord.trans_lt (lt_of_le_of_lt hM (Nat.lt_succ_self M)))
  have hz : w-z = 0 := e.injective (by simpa only [map_zero] using he)
  exact (sub_eq_zero.1 hz).symm

/-- Closed radius-R primitive neighborhoods are disjoint within each color.
The statement is simultaneous for all deterministic centers. -/
theorem lattice_disjoint_neighborhoods (Λ : Submodule ℤ Plane)
    [DiscreteTopology Λ] [IsZLattice ℝ Λ] (R : ℝ) :
    ∃ q : ℕ+, ∃ col : Λ → Fin (q : ℕ), ∀ r : Fin (q : ℕ),
      Pairwise (fun z w : {z : Λ // col z = r} =>
        Disjoint {v : Λ | ‖(v : Plane)-z.val‖ ≤ R}
          {v : Λ | ‖(v : Plane)-w.val‖ ≤ R}) := by
  obtain ⟨q,col,hcol⟩ := lattice_finite_coloring Λ (2*R)
  refine ⟨q,col,fun r z w hne => Set.disjoint_left.2 (fun v hv hw => ?_)⟩
  change ‖(v : Plane)-z.val‖ ≤ R at hv
  change ‖(v : Plane)-w.val‖ ≤ R at hw
  have hn : ‖(w.val : Plane)-z.val‖ ≤ 2*R := by
    calc _ = ‖((w.val : Plane)-v)+((v : Plane)-z.val)‖ := by rw [sub_add_sub_cancel]
      _ ≤ _ := norm_add_le _ _
      _ ≤ R+R := add_le_add (by simpa only [norm_sub_rev] using hw) hv
      _ = _ := by ring
  exact hne (Subtype.ext (hcol z.val w.val (z.property.trans w.property.symm) hn))

end AhlbergHoffman.Strict.R415.P4
