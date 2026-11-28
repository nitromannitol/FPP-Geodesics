/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.IdealAux.CompatMax
public import AhlbergHoffman.A2.PartB.TransferAux.Trap
public import AhlbergHoffman.A2.PartB.TransferAux.Resample.Trap
public import AhlbergHoffman.A2.PartB.CornerAux.Endpoint

/-!
# Compatibility of the rooted infimum family

The rooted infimum `G x` of the ideal satisfies `G (G x i) = G x [i, ∞)`. Pathwise, from the
maximum case of the one-sided root transfer (passed in as a premise equal to its conclusion
at the configuration), global upper closure of the ideal, and the cut-order bookkeeping.
Only the existence of an ideal ray strictly below the suffix is used, so the case of the infimum
inside the ideal is covered together with the case outside.
-/

@[expose] public section

open Set
open AhlbergHoffman.Planar

namespace AhlbergHoffman.A2.PartB.Ideal

/-- The conclusion of the maximum case of the one-sided root transfer at one configuration. -/
def TransferMaxAt (ω : Config) (FL FU FE : ℤ × ℤ → ℕ → ℤ × ℤ) : Prop :=
  ∀ (v x : ℤ × ℤ) (m : ℕ) (h : ℕ → ℤ × ℤ), h ∈ rays ω v →
    ¬ AgreeUpTo h (FL v) m → ¬ AgreeUpTo h (FU v) m → ¬ AgreeUpTo h (FE v) m →
    EndsIcc (FL v) (FU v) h →
    (∀ h' ∈ rays ω v, AgreeUpTo h' h m → h' = h ∨ EndsCCW (FE v) h' h) →
    ∀ k : ℕ → ℤ × ℤ, IsGeodesicPrefixLimit ω x h k →
      Coalesce k h ∨ Coalesce k (FE v) ∨ EndsCCW (FE v) h k

theorem compat_suffix_eq {ω : Config} {𝒰 : Set (ℕ → ℤ × ℤ)}
    {FL FU FE G : ℤ × ℤ → ℕ → ℤ × ℤ} (env : CompatEnv ω 𝒰 FL FU FE G)
    (hB : TransferMaxAt ω FL FU FE) (x : ℤ × ℤ) (i : ℕ) :
    G (G x i) = fun n => G x (i + n) := by
  have hω := env.metric
  by_contra hne
  set z : ℤ × ℤ := G x i with hzdef
  set a : ℕ → ℤ × ℤ := fun n => G x (i + n) with hadef
  have ha : a ∈ rays ω z := R418.Trap.mem_rays_suffix (env.hG x).1 i
  have hca : Coalesce (G x) a := ⟨i, 0, fun n => by simp only [Nat.zero_add]; rfl⟩
  have hasec : EndsIcc (FL z) (FU z) a :=
    endsIcc_congr_coalesce (env.Lc x z) (env.Uc x z) hca (env.hG x).2.1
  obtain ⟨hLz, hUz, hEz⟩ := env.refs z
  have hbelow := infimum_le_suffix hω env.refs env.ext env.Lc env.Uc env.tail
    (fun y => ⟨(env.hG y).1, (env.hG y).2.1, (env.hG y).2.2.1, (env.hG y).2.2.2⟩) x i
  have hlt : EndsCCW (FE z) (G z) a := by
    rcases hbelow with he | ho
    · exact (hne he).elim
    · exact ho
  have hGzE : G z ≠ FE z := fun he =>
    not_endsIcc_exterior hω hLz hUz hEz (env.ext z) (he ▸ (env.hG z).2.1)
  have hGza : G z ≠ a := hlt.distinct.2.1
  obtain ⟨g, hg𝒰, hgz, hgag⟩ := (env.hG z).2.2.1
    (max (splitIndex (FE z) (G z)) (splitIndex a (G z)) + 1)
  have hga : EndsCCW (FE z) g a :=
    (endsCCW_iff_of_agreeUpTo hω hEz ha (env.hG z).1 hgz (Ne.symm hGzE) (Ne.symm hGza)
      hgag).2 hlt
  obtain ⟨M, h, hhz, hh𝒰, hhsec, hha, hFLha, hnL, hnU, hnE, hmaxM⟩ :=
    exists_ideal_cylinder_max env ha hasec hg𝒰 hgz hga
  -- the trapping interval
  have hbet : EndsCCW (FL x) h (G x) := by
    have h1 : EndsCCW (FL x) h a := (PartA.endsCCW_congr_coalesce_aux (env.Lc z x)).1 hFLha
    have h2 : EndsCCW (G x) (FL x) h :=
      (PartA.endsCCW_congr_coalesce_aux (PartA.coalesce_symmetric hca)).1 h1.rotate.rotate
    exact h2.rotate
  obtain ⟨k, hk⟩ := CornerAux.exists_geodesicPrefixLimit hω (x := x) hhz
  have hkx : k ∈ rays ω x := Transfer.mem_rays_of_prefixLimit hk
  obtain ⟨hLx, hUx, hEx⟩ := env.refs x
  have kmem : EndsIcc (FL x) (FU x) k → k ∈ 𝒰 := by
    intro hksec
    rcases hB z x M h hhz hnL hnU hnE hhsec hmaxM k hk with hc | hc | ho
    · exact (env.tail k h (by rw [hkx.1]; exact hkx) (by rw [hhz.1]; exact hhz) hc).2 hh𝒰
    · exfalso
      have hkE : k = FE x := eq_of_coalesce_of_mem_rays hω hkx hEx
        (PartA.coalesce_trans hc (env.Ec z x))
      exact not_endsIcc_exterior hω hLx hUx hEx (env.ext x) (hkE ▸ hksec)
    · exact env.up h hh𝒰 k (by rw [hkx.1]; exact hkx) (by rw [hkx.1]; exact hksec)
        (by rw [hhz.1]; exact ho)
  rcases Transfer.prefixLimit_in_endInterval_of_endsCCW hω hLx (env.hG x).1 hhz hbet hk
    with hc | hc | ho
  · -- k = FL x lies in the ideal
    have hkL : k = FL x := eq_of_coalesce_of_mem_rays hω hkx hLx hc
    exact env.notL x (hkL ▸ kmem (Or.inl hc))
  · -- k = G x meets h at z, so a = h
    have hkG : k = G x := eq_of_coalesce_of_mem_rays hω hkx (env.hG x).1 hc
    have hkh : Coalesce k h :=
      Transfer.coalesce_of_prefixLimit_meets hω hhz hk (i := i) (j := 0)
        (by rw [hkG, hhz.1])
    have hah : Coalesce a h :=
      PartA.coalesce_trans (PartA.coalesce_symmetric hca) (hkG ▸ hkh)
    exact hha.distinct.2.1 (eq_of_coalesce_of_mem_rays hω hhz ha
      (PartA.coalesce_symmetric hah))
  · -- FL x < k < G x: k is in the ideal below the infimum
    have hGL : G x ≠ FL x := Ne.symm ho.left_ne_right
    have hFEFL : EndsCCW (FE x) (FL x) (G x) ∧ EndsIcc (FL x) (FU x) k := by
      rcases (env.hG x).2.1 with hc | hc | hGo
      · exact (hGL (eq_of_coalesce_of_mem_rays hω (env.hG x).1 hLx hc)).elim
      · have hGU : G x = FU x := eq_of_coalesce_of_mem_rays hω (env.hG x).1 hUx hc
        refine ⟨?_, Or.inr (Or.inr (hGU ▸ ho))⟩
        rw [hGU]
        exact (env.ext x).rotate
      · exact ⟨cut_FL_lt (env.ext x) hGo, Or.inr (Or.inr (cut_trans ho hGo))⟩
    have hk𝒰 := kmem hFEFL.2
    have hFLGE : EndsCCW (FL x) (G x) (FE x) := hFEFL.1.rotate
    have hFEkG : EndsCCW (FE x) k (G x) :=
      (Transfer.endsCCW_trans_at_cut ho hFLGE).rotate.rotate
    rcases (env.hG x).2.2.2 k hk𝒰 hkx with he | hlt'
    · exact hFEkG.distinct.2.1 he.symm
    · exact hFEkG.not_swap hlt'

end AhlbergHoffman.A2.PartB.Ideal
