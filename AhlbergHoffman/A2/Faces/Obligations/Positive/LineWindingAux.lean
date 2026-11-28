/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Infra.Planar.LineWinding
public import AhlbergHoffman.A2.PartC.WedgeAux.LinePolygon
public import Mathlib.Order.Filter.Ultrafilter.Basic

public section

open Filter SimpleGraph

namespace AhlbergHoffman.A2.Faces

open AhlbergHoffman.Planar

/-- The polygon winding bounds also hold at faces whose lower left vertex is on the polygon. -/
theorem lineWinding_cycle_values {u : ℤ × ℤ} {w : squareLattice.Walk u u}
    (hw : w.IsCycle) :
    ∃ k : ℤ, (∀ z, winding w z = k ∨ winding w z = k - 1) ∧
      ∀ d ∈ w.darts, winding w (leftFace d.fst d.snd) = k := by
  classical
  -- the common value of the left squares
  have hne : w.darts ≠ [] := by
    intro h
    apply hw.not_nil
    rw [← Walk.length_eq_zero_iff, ← Walk.length_darts, h, List.length_nil]
  obtain ⟨d₀, hd₀⟩ := List.exists_mem_of_ne_nil _ hne
  have hconst : ∀ d ∈ w.darts, winding w (leftFace d.fst d.snd) =
      winding w (leftFace d₀.fst d₀.snd) := by
    intro d hd
    refine isChain_forall_eq (f := fun d : squareLattice.Dart => winding w (leftFace d.fst d.snd))
      (Walk.isChain_dartAdj_darts w) ?_ d hd d₀ hd₀
    intro x hx y hy hxy
    have hxy' : x.snd = y.fst := hxy
    have hm : ∀ d ∈ w.darts, (d.fst, d.snd) ∈ w.darts.map (·.toProd) :=
      fun d hd => List.mem_map.2 ⟨d, hd, rfl⟩
    have hy' : (x.snd, y.snd) ∈ w.darts.map (·.toProd) := by rw [hxy']; exact hm y hy
    have h1 := IsCycle.winding_leftFace_eq hw (hm x hx) hy'
    exact h1.trans (by rw [hxy'])
  obtain ⟨k, hk⟩ : ∃ k, winding w (leftFace d₀.fst d₀.snd) = k := ⟨_, rfl⟩
  rw [hk] at hconst
  have hkey : ∀ a b c y : ℤ × ℤ, (a, b) ∈ w.darts.map (·.toProd) →
      (b, c) ∈ w.darts.map (·.toProd) → squareLattice.Adj b y → y ∉ w.support →
        winding w y = if CcwSBtw (c - b) (y - b) (a - b) then k else k - 1 := by
    intro a b c y h h' hby hy
    have hab : squareLattice.Adj a b := by
      obtain ⟨d, -, hde⟩ := List.mem_map.1 h
      have := d.adj; rwa [show d.fst = a from congrArg Prod.fst hde,
        show d.snd = b from congrArg Prod.snd hde] at this
    have hbc : squareLattice.Adj b c := by
      obtain ⟨d, -, hde⟩ := List.mem_map.1 h'
      have := d.adj; rwa [show d.fst = b from congrArg Prod.fst hde,
        show d.snd = c from congrArg Prod.snd hde] at this
    have hne : dirIndex (a - b) ≠ dirIndex (c - b) := fun he =>
      IsCycle.ne_of_mem hw h h' (eq_of_dirIndex_sub_eq hab.symm hbc he)
    have hP := isWindingPair_winding w
    have hy' : y = b + unitVec (dirIndex (y - b)) := by
      rw [unitVec_dirIndex_sub hby]; exact (add_sub_cancel b y).symm
    have hval : winding w y = winding w (face b (dirIndex (y - b))) := by
      conv_lhs => rw [hy']
      apply hP.eq_face_of_untouched
      intro i
      rw [← hy']
      exact walkNet_eq_zero_of_notMem hy _
    have hkb : winding w (face b (dirIndex (c - b))) = k := by
      obtain ⟨d, hd, hde⟩ := List.mem_map.1 h'
      have := hconst d hd
      rw [show d.fst = b from congrArg Prod.fst hde,
        show d.snd = c from congrArg Prod.snd hde] at this
      exact this
    rw [hval, hP.face_eq_of_turn hne (IsCycle.walkNet_unitVec hw h h'), hkb]
    have hyc : dirIndex (y - b) ≠ dirIndex (c - b) := fun he => by
      have := eq_of_dirIndex_sub_eq hby hbc he
      subst this
      obtain ⟨d, hd, hde⟩ := List.mem_map.1 h'
      exact hy (by rw [← show d.snd = y from congrArg Prod.snd hde]
                   exact Walk.dart_snd_mem_support_of_mem_darts _ hd)
    by_cases hs : CcwSBtw (c - b) (y - b) (a - b)
    · rw [ite_eq_left (Or.inr (show sbtw (dirIndex (c - b)) (dirIndex (y - b))
        (dirIndex (a - b)) from hs)), ite_eq_left hs]; ring
    · rw [ite_eq_right (show ¬ (dirIndex (y - b) = dirIndex (c - b) ∨
        sbtw (dirIndex (c - b)) (dirIndex (y - b)) (dirIndex (a - b))) from by
          rintro (h | h)
          · exact hyc h
          · exact hs h), ite_eq_right hs]
  -- every vertex of the cycle has an incoming and an outgoing step
  have hinout : ∀ b ∈ w.support, ∃ a c, (a, b) ∈ w.darts.map (·.toProd) ∧
      (b, c) ∈ w.darts.map (·.toProd) := by
    intro b hb
    have hin : b ∈ w.darts.map (·.snd) := by
      rw [Walk.map_snd_darts]
      by_cases hbu : b = u
      · subst hbu; exact Walk.end_mem_tail_support hw.not_nil
      · rw [← Walk.cons_tail_support] at hb
        exact (List.mem_cons.1 hb).resolve_left hbu
    have hout : b ∈ w.darts.map (·.fst) := by
      have := Walk.map_fst_darts_append w
      rw [← this, List.mem_append, List.mem_singleton] at hb
      rcases hb with hb | rfl
      · exact hb
      · cases w with
        | nil => exact absurd hw.not_nil (by simp)
        | cons h p => simp
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hin
    obtain ⟨d', hd', hd'e⟩ := List.mem_map.1 hout
    refine ⟨d.fst, d'.snd, List.mem_map_of_mem hd, ?_⟩
    rw [← hd'e]
    exact List.mem_map_of_mem hd'
  have hvals : ∀ z ∉ w.support, winding w z = k ∨ winding w z = k - 1 := by
    intro z hz
    obtain ⟨p⟩ := squareLattice_connected.preconnected z u
    obtain ⟨y, b, hy, hb, hyb, q, hq⟩ :=
      exists_adj_mem_of_walk (S := {v | v ∈ w.support}) p hz (Walk.start_mem_support w)
    rw [winding_eq_of_walk w q hq]
    obtain ⟨a, c, h, h'⟩ := hinout b hb
    rw [hkey a b c y h h' hyb.symm hy]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  refine ⟨k, ?_, hconst⟩
  intro z
  by_cases hz : z ∈ w.support
  · obtain ⟨a, c, ha, hc⟩ := hinout z hz
    obtain ⟨d, hd, he⟩ := List.mem_map.mp hc
    have hzc : squareLattice.Adj z c := by
      have h := d.adj
      rwa [show d.fst = z from congrArg Prod.fst he,
        show d.snd = c from congrArg Prod.snd he] at h
    have haz : squareLattice.Adj a z := by
      obtain ⟨e, _, he⟩ := List.mem_map.mp ha
      have h := e.adj
      rwa [show e.fst = a from congrArg Prod.fst he,
        show e.snd = z from congrArg Prod.snd he] at h
    have hne : dirIndex (a - z) ≠ dirIndex (c - z) := fun h =>
      IsCycle.ne_of_mem hw ha hc (eq_of_dirIndex_sub_eq haz.symm hzc h)
    have hkz : winding w (face z (dirIndex (c - z))) = k := by
      have h := hconst d hd
      rwa [show d.fst = z from congrArg Prod.fst he,
        show d.snd = c from congrArg Prod.snd he] at h
    have h := (isWindingPair_winding w).face_eq_of_turn hne
      (IsCycle.walkNet_unitVec hw ha hc) 0
    rw [hkz] at h
    change winding w z = _ at h
    split_ifs at h <;> simp_all
  · exact hvals z hz

end AhlbergHoffman.A2.Faces
