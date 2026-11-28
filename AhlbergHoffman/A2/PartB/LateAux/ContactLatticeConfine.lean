/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.LateAux.ContactLatticeSides

/-! # Confinement after the last lower-boundary contact -/

@[expose] public section

open Set

namespace AhlbergHoffman.A2.PartB.Late

open AhlbergHoffman.Planar

/-- A last lower-boundary contact beyond the boundary's last band visit
starts a suffix in the closed sector. Returns of the boundary to the band
before that cut are allowed. -/
theorem inSector_after_last_lower_contact {ω : Config} (hω : IsMetricConfig ω)
    {L U g : ℕ → ℤ × ℤ} {v w : ℤ × ℤ}
    (hL : L ∈ rays ω w) (hU : U ∈ rays ω w) (hLU : ¬ Coalesce L U)
    (hg : g ∈ rays ω v) (hsect : EndsIcc L U g)
    {S : ℕ → ℤ × ℤ} (hS : Planar.IsRay squareLattice S)
    (hgS : Disjoint (range g) (range S)) (hLgS : EndsCCW L g S)
    {s c i k : ℕ} (hsc : S s = L c) (hck : c < k)
    (hcut : ∀ t, c < t → L t ∉ range S)
    (hik : g i = L k) (hlast : ∀ n, i < n → g n ∉ range L) :
    ∀ n, i ≤ n → InSector L U (g n) := by
  have hLr := Glue.isRay_planar hω.1 hL.2
  have hUr := Glue.isRay_planar hω.1 hU.2
  have hgr := Glue.isRay_planar hω.1 hg.2
  have hroot : L 0 = U 0 := hL.1.trans hU.1.symm
  have hne : L ≠ U := fun he => hLU ⟨0, 0, fun n => by simp only [he, Nat.zero_add]⟩
  have htree := Glue.treeLike_of_mem_rays hω.2.2 hL hU
  let q := fun n => g (i + n)
  have hq : q ∈ rays ω (L k) := by
    rw [← hik]
    exact R418.Trap.mem_rays_suffix hg i
  have hqsect : EndsIcc L U q :=
    (endsIcc_congr_coalesce ⟨0, 0, fun _ => rfl⟩ ⟨0, 0, fun _ => rfl⟩
      (coalesce_suffix g i)).mp hsect
  by_cases hkfork : k ≤ splitIndex L U
  · have hconf := inSector_of_root_on_common_stem hω hL hU hLU hkfork hq hqsect
    intro n hn
    have h := hconf (n - i)
    simpa only [q, Nat.add_sub_of_le hn] using h
  have hfork : splitIndex L U < k := by omega
  intro n hin
  by_cases hni : n = i
  · subst n
    exact Or.inl ⟨k, hik.symm⟩
  have hin' : i < n := by omega
  have hnL := hlast n hin'
  by_cases hnU : g n ∈ range U
  · exact Or.inr (Or.inl hnU)
  apply Or.inr ∘ Or.inr
  by_cases hprior : ∃ t, i < t ∧ t ≤ n ∧ g t ∈ range U
  · obtain ⟨t, hit, htn, htU⟩ := hprior
    have hfutureU := ray_notMem_range_after_departure hω hg hU htU htn hnU
    have hstrict : EndsCCW L g U := by
      rcases hsect with hc | hc | ho
      · obtain ⟨a, b, hab⟩ := hc
        exact False.elim (hlast (a + i + 1) (by omega)
          ⟨b + (i + 1), by simpa only [Nat.add_assoc] using (hab (i + 1)).symm⟩)
      · obtain ⟨a, b, hab⟩ := hc
        exact False.elim (hfutureU (a + n) (by omega)
          ⟨b + n, (hab n).symm⟩)
      · exact ho
    let r := fun j => g (n + j)
    have hr : Planar.IsRay squareLattice r := isRay_shift hgr n
    have hrL : Disjoint (range r) (range L) := by
      refine disjoint_left.mpr ?_
      rintro z ⟨j, rfl⟩ hz
      exact hlast (n + j) (by omega) hz
    have hrU : Disjoint (range r) (range U) := by
      refine disjoint_left.mpr ?_
      rintro z ⟨j, rfl⟩ hz
      exact hfutureU (n + j) (by omega) hz
    have horder : EndsCCW L r U := (endsCCW_congr_mid (coalesce_suffix g n)).mp hstrict
    have hside := (endsCCW_iff_isRightOf_of_disjoint hLr hUr hr hroot.symm htree hne
      hrL hrU).mp horder
    simpa only [r, Nat.add_zero] using hside
  · have hnoU : ∀ j, i < j → j ≤ n → g j ∉ range U :=
      fun j hij hjn hj => hprior ⟨j, hij, hjn, hj⟩
    have hqS : Disjoint (range q) (range S) := hgS.mono_left (by
      rintro z ⟨j, rfl⟩
      exact ⟨i + j, rfl⟩)
    have hqoff : ∀ j, 0 < j → q j ∉ range L :=
      fun j hj => hlast (i + j) (by omega)
    have hq0 : q 0 = L k := by simpa only [q, Nat.add_zero] using hik
    have horder : EndsCCW L q S := (endsCCW_congr_mid (coalesce_suffix g i)).mp hLgS
    have hstep := isRightOf_first_step_after_late_lower_contact hLr hS
      (isRay_shift hgr i) hroot hne hsc hck hfork hcut hq0 hqoff hqS horder
      (hnoU (i + 1) (by omega) (by omega))
    have hstep' : IsRightOf (lineOfRays L U) (g (i + 1)) := hstep
    exact (isRightOf_iff_of_seq hgr.adj (show i + 1 ≤ n by omega) (by
      intro j hij hjn hjline
      rcases range_lineOfRays_subset L U hjline with hjL | hjU
      · exact hlast j (by omega) hjL
      · exact hnoU j (by omega) hjn hjU)).mp hstep'

end AhlbergHoffman.A2.PartB.Late
