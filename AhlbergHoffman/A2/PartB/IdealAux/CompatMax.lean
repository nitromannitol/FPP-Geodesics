/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.IdealAux.CompatOrder

/-!
# The maximum of a refined cylinder around an ideal ray below a given ray

Given an ideal ray `g` at `z` strictly below a ray `a` (in the order cut at the exterior
end), the maximum `h` of a sufficiently deep cylinder around `g` is again in the ideal
(global upper closure), lies in the sector, is strictly below `a`, avoids the exterior
cut and both sector boundaries, and is the maximum of its own cylinder in the cut order.
-/

@[expose] public section

open Set
open AhlbergHoffman.Planar

namespace AhlbergHoffman.A2.PartB.Ideal

theorem exists_ideal_cylinder_max {ω : Config} {𝒰 : Set (ℕ → ℤ × ℤ)}
    {FL FU FE G : ℤ × ℤ → ℕ → ℤ × ℤ} (env : CompatEnv ω 𝒰 FL FU FE G)
    {z : ℤ × ℤ} {a g : ℕ → ℤ × ℤ} (ha : a ∈ rays ω z)
    (hasec : EndsIcc (FL z) (FU z) a)
    (hg𝒰 : g ∈ 𝒰) (hgz : g ∈ rays ω z) (hga : EndsCCW (FE z) g a) :
    ∃ M h, h ∈ rays ω z ∧ h ∈ 𝒰 ∧ EndsIcc (FL z) (FU z) h ∧ EndsCCW (FE z) h a ∧
      EndsCCW (FL z) h a ∧ ¬ AgreeUpTo h (FL z) M ∧ ¬ AgreeUpTo h (FU z) M ∧
      ¬ AgreeUpTo h (FE z) M ∧
      ∀ h' ∈ rays ω z, AgreeUpTo h' h M → h' = h ∨ EndsCCW (FE z) h' h := by
  have hω := env.metric
  obtain ⟨hLz, hUz, hEz⟩ := env.refs z
  have hg0 : g 0 = z := hgz.1
  have hgsec : EndsIcc (FL z) (FU z) g := by
    simpa only [hg0] using (env.sub g hg𝒰).2
  have hgL : g ≠ FL z := fun he => env.notL z (he ▸ hg𝒰)
  have hgE : g ≠ FE z := fun he =>
    not_endsIcc_exterior hω hLz hUz hEz (env.ext z) (he ▸ hgsec)
  have hgA : g ≠ a := hga.distinct.2.1
  have hgU : g ≠ FU z := by
    intro he
    by_cases haL : a = FL z
    · have h1 : EndsCCW (FE z) (FL z) (FU z) := (env.ext z).rotate
      rw [he, haL] at hga
      exact h1.not_swap hga
    · have haU : a ≠ FU z := fun h2 => hgA (he.trans h2.symm)
      have h2 := endsCCW_of_endsIcc hω hLz hUz ha hasec haL haU
      rw [he] at hga
      exact (cut_lt_FU (env.ext z) h2).not_swap hga
  have hgccw : EndsCCW (FL z) g (FU z) := endsCCW_of_endsIcc hω hLz hUz hgz hgsec hgL hgU
  let M : ℕ := max (max (splitIndex (FL z) g) (splitIndex (FU z) g))
    (max (splitIndex (FE z) g) (splitIndex a g)) + 1
  have hML : splitIndex (FL z) g + 1 ≤ M := by omega
  have hMU : splitIndex (FU z) g + 1 ≤ M := by omega
  have hME : splitIndex (FE z) g + 1 ≤ M := by omega
  have hMA : splitIndex a g + 1 ≤ M := by omega
  have hL0 : FL z 0 = g 0 := hLz.1.trans hg0.symm
  have hU0 : FU z 0 = g 0 := hUz.1.trans hg0.symm
  have hE0 : FE z 0 = g 0 := hEz.1.trans hg0.symm
  have hA0 : a 0 = g 0 := ha.1.trans hg0.symm
  obtain ⟨sel, -, hsel⟩ := Transfer.exists_measurable_cylinder_extremum true z g M
  obtain ⟨hh, hagree, hmax⟩ := hsel ω hω ⟨g, hgz, fun _ _ => rfl⟩
  set h := sel ω with hdef
  have hmax' : ∀ b ∈ rays ω z, AgreeUpTo b g M → rayCode b ≤ rayCode h := by
    intro b hb hbg
    simpa using hmax b hb hbg
  have hgrefl : AgreeUpTo g g M := fun _ _ => rfl
  have hcutg : ¬ AgreeUpTo g (FE z) M :=
    not_agreeUpTo_of_cylinder hE0 (Ne.symm hgE) hME hgrefl
  have hgh : AgreeUpTo g h M := agreeUpTo_symm' hagree
  have hle : g = h ∨ EndsCCW (FE z) g h :=
    (eq_or_endsCCW_iff_rayCode_le hω hEz hgz hh hgh hcutg).2 (hmax' g hgz hgrefl)
  have hmono (T : ℕ → ℤ × ℤ) (hT : splitIndex T g + 1 ≤ M) :
      splitIndex T g ≤ max (splitIndex (FL z) g) (splitIndex T g) := by omega
  have hsecccw : EndsCCW (FL z) h (FU z) := by
    refine (endsCCW_iff_of_agreeUpTo hω hLz hUz hgz hh (Ne.symm hgL) (Ne.symm hgU)
      (agreeUpTo_mono' hagree (by omega))).2 hgccw
  have hsech : EndsIcc (FL z) (FU z) h := Or.inr (Or.inr hsecccw)
  have hh𝒰 : h ∈ 𝒰 := by
    rcases hle with he | ho
    · exact he ▸ hg𝒰
    · exact env.up g hg𝒰 h (by rw [hh.1]; exact hh) (by rw [hh.1]; exact hsech)
        (by rw [hg0]; exact ho)
  have hha : EndsCCW (FE z) h a :=
    (endsCCW_iff_of_agreeUpTo hω hEz ha hgz hh (Ne.symm hgE) (Ne.symm hgA)
      (agreeUpTo_mono' hagree (by omega))).2 hga
  refine ⟨M, h, hh, hh𝒰, hsech, hha,
    Transfer.endsCCW_trans_at_cut (cut_FL_lt (env.ext z) hsecccw) hha,
    not_agreeUpTo_of_cylinder hL0 (Ne.symm hgL) hML hagree,
    not_agreeUpTo_of_cylinder hU0 (Ne.symm hgU) hMU hagree,
    not_agreeUpTo_of_cylinder hE0 (Ne.symm hgE) hME hagree, ?_⟩
  intro h' hh' hh'h
  have hh'g : AgreeUpTo h' g M := agreeUpTo_trans' hh'h hagree
  have hcut' : ¬ AgreeUpTo h' (FE z) M :=
    not_agreeUpTo_of_cylinder hE0 (Ne.symm hgE) hME hh'g
  exact (eq_or_endsCCW_iff_rayCode_le hω hEz hh' hh hh'h hcut').2 (hmax' h' hh' hh'g)

end AhlbergHoffman.A2.PartB.Ideal
