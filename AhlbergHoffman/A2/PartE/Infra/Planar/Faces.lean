/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.CornerFlux.Contour.Local
public import AhlbergHoffman.Infra.Planar.Winding
public import AhlbergHoffman.Infra.Planar.Square

/-!
# Winding numbers across the faces of lattice cells

Deterministic planar facts used for the pocket argument in the crossing system.

* `windingPair_step`: a winding pair jumps across the dual step `q → q + step i` by minus the net
  count of the crossed primal edge `corner q i → corner q (i + 1)`.
* `face_corner`, `rightFace_corner`, `leftFace_corner`: the cell `q` is the right face, and
  `q + step i` the left face, of the primal step `corner q (i + 1) → corner q i`.
* `exists_winding_faces_of_isCycle`: the Jordan theorem for simple lattice polygons with the values
  of the winding number on the left and right faces of every dart exported.
* `mem_range_of_mem_support_inBox`: a cycle whose darts near a box are steps of a line meets the
  box only on that line.
-/

@[expose] public section

open SimpleGraph

namespace AhlbergHoffman.A2.PartE

open AhlbergHoffman.Planar
open AhlbergHoffman.A2.PartB.CornerFlux

/-- A winding pair jumps across the dual step through an edge by the net count of that edge. -/
theorem windingPair_step {W : ℤ × ℤ → ℤ} {N : ℤ × ℤ → ℤ × ℤ → ℤ} (hP : IsWindingPair W N)
    (q : ℤ × ℤ) (i : Fin 4) :
    W (q + Contour.step i) = W q - N (Contour.corner q i) (Contour.corner q (i + 1)) := by
  obtain ⟨a, b⟩ := q
  fin_cases i
  · have h := hP.up (a, b - 1)
    have h' := hP.antisymm (a + 1, b) (a, b)
    simp [Contour.step, Contour.corner] at h h' ⊢
    rw [show (a, b + -1) = (a, b - 1) by simp [sub_eq_add_neg]]
    linarith
  · have h := hP.right (a, b)
    simp [Contour.step, Contour.corner] at h ⊢
    linarith
  · have h := hP.up (a, b)
    simp [Contour.step, Contour.corner] at h ⊢
    linarith
  · have h := hP.right (a - 1, b)
    have h' := hP.antisymm (a, b) (a, b + 1)
    simp [Contour.step, Contour.corner] at h h' ⊢
    rw [show (a + -1, b) = (a - 1, b) by simp [sub_eq_add_neg]]
    linarith

theorem face_corner (q : ℤ × ℤ) (j : Fin 4) : face (Contour.corner q j) j = q := by
  obtain ⟨a, b⟩ := q
  fin_cases j <;> simp [face, Contour.corner]

theorem rightFace_corner (q : ℤ × ℤ) (i : Fin 4) :
    rightFace (Contour.corner q (i + 1)) (Contour.corner q i) = q := by
  obtain ⟨a, b⟩ := q
  fin_cases i <;> simp [rightFace, face, dirIndex, Contour.corner]
  rfl

theorem leftFace_corner (q : ℤ × ℤ) (i : Fin 4) :
    leftFace (Contour.corner q (i + 1)) (Contour.corner q i) = q + Contour.step i := by
  obtain ⟨a, b⟩ := q
  fin_cases i <;> simp [leftFace, face, dirIndex, Contour.corner, Contour.step] <;> omega

/-- A vertex of a simple lattice polygon lying in a box, all of whose darts touching the box are
steps of a line `Λ`, lies on `Λ`. -/
theorem mem_range_of_mem_support_inBox {u : ℤ × ℤ} {Λ : ℤ → ℤ × ℤ}
    {w : squareLattice.Walk u u} {r₀ : ℤ} (hw : w.IsCycle)
    (hlocal : ∀ d ∈ w.darts, InBox r₀ d.fst ∨ InBox r₀ d.snd →
      ∃ m : ℤ, d.toProd = (Λ m, Λ (m + 1)))
    {v : ℤ × ℤ} (hvBox : InBox r₀ v) (hv : v ∈ w.support) : v ∈ Set.range Λ := by
  have hstart : v ∈ w.darts.map (·.fst) := by
    have heq := Walk.map_fst_darts_append w
    rw [← heq] at hv
    simp only [List.mem_append, List.mem_singleton] at hv
    rcases hv with hv | rfl
    · exact hv
    · cases w with
      | nil => exact absurd hw.not_nil (by simp)
      | cons hadj p => simp
  obtain ⟨d, hd, hdfst⟩ := List.mem_map.mp hstart
  have hdbox : InBox r₀ d.fst := by simpa [hdfst] using hvBox
  obtain ⟨m, hm⟩ := hlocal d hd (Or.inl hdbox)
  exact ⟨m, (congrArg Prod.fst hm).symm.trans hdfst⟩

/-- A dart of a simple cycle is not traversed backwards. -/
private theorem faces_not_mem_reverse {u : ℤ × ℤ} {w : squareLattice.Walk u u} (hw : w.IsCycle)
    {a b : ℤ × ℤ} (h : (a, b) ∈ w.darts.map (·.toProd)) :
    (b, a) ∉ w.darts.map (·.toProd) := by
  intro h'
  obtain ⟨d, hd, hde⟩ := List.mem_map.1 h
  obtain ⟨d', hd', hde'⟩ := List.mem_map.1 h'
  have hedge : d.edge = d'.edge := by
    rw [Dart.edge, Dart.edge, hde, hde']; exact Sym2.eq_swap
  have : d = d' := List.inj_on_of_nodup_map hw.edges_nodup hd hd' hedge
  subst this
  rw [hde] at hde'
  have hab : a = b := (Prod.mk.inj hde').1
  exact d.adj.ne (by rw [show d.fst = a from congrArg Prod.fst hde,
    show d.snd = b from congrArg Prod.snd hde, hab])

/-- Jordan theorem for simple lattice polygons with the faces of the darts: the same constant `k`
as in `exists_winding_of_isCycle`, which is also the winding number of the left face of every dart
(and one less on its right face). The proof of `exists_winding_of_isCycle` is re-run because it
hides the value of the left faces behind an existential. -/
theorem exists_winding_faces_of_isCycle {u : ℤ × ℤ} {w : squareLattice.Walk u u}
    (hw : w.IsCycle) :
    ∃ k : ℤ, (k = 0 ∨ k = 1) ∧
      (∀ a b c y : ℤ × ℤ, (a, b) ∈ w.darts.map (·.toProd) → (b, c) ∈ w.darts.map (·.toProd) →
        squareLattice.Adj b y → y ∉ w.support →
          winding w y = if CcwSBtw (c - b) (y - b) (a - b) then k else k - 1) ∧
      ∀ a b : ℤ × ℤ, (a, b) ∈ w.darts.map (·.toProd) →
        winding w (leftFace a b) = k ∧ winding w (rightFace a b) = k - 1 := by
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
  have hP := isWindingPair_winding w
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
  refine ⟨k, ?_, hkey, ?_⟩
  · -- a vertex to the right of the whole cycle has winding number zero
    obtain ⟨M, hM⟩ := exists_bound_list w.support (·.1)
    have hz0 : ((M, 0) : ℤ × ℤ) ∉ w.support := fun h => by have := hM _ h; simp at this
    have hw0 : winding w (M, 0) = 0 := by
      rw [winding_eq_crossSum]
      exact crossSum_eq_zero_of_support w (Or.inl fun x hx => by have := hM x hx; simp; omega)
    rcases hvals _ hz0 with h | h <;> omega
  · -- the faces of a dart
    intro a b h
    have hab : squareLattice.Adj a b := by
      obtain ⟨d, -, hde⟩ := List.mem_map.1 h
      have := d.adj; rwa [show d.fst = a from congrArg Prod.fst hde,
        show d.snd = b from congrArg Prod.snd hde] at this
    have hleft : winding w (leftFace a b) = k := by
      obtain ⟨d, hd, hde⟩ := List.mem_map.1 h
      have := hconst d hd
      rw [show d.fst = a from congrArg Prod.fst hde,
        show d.snd = b from congrArg Prod.snd hde] at this
      exact this
    refine ⟨hleft, ?_⟩
    have hstep := hP.face_step a (dirIndex (b - a))
    have hb : a + unitVec (dirIndex (b - a)) = b := by
      rw [unitVec_dirIndex_sub hab]; exact add_sub_cancel a b
    rw [hb, IsCycle.walkNet_eq hw, ite_eq_left h, ite_eq_right (faces_not_mem_reverse hw h)] at hstep
    have : winding w (leftFace a b) = winding w (rightFace a b) + 1 := by
      simpa [leftFace, rightFace] using hstep
    omega

end AhlbergHoffman.A2.PartE
