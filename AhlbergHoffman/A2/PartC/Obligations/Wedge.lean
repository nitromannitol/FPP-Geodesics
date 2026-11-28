/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core
public import AhlbergHoffman.Statements.Dir
public import Mathlib.Logic.Equiv.Fin.Rotate
public import AhlbergHoffman.A2.PartC.WedgeAux.Stem
public import AhlbergHoffman.A2.PartC.WedgeAux.Closure
public import AhlbergHoffman.A2.PartC.WedgeAux.Cone
public import AhlbergHoffman.A2.PartC.WedgeAux.Empty
public import AhlbergHoffman.A2.PartC.WedgeAux.Additivity
public import AhlbergHoffman.A2.PartC.WedgeAux.Partition
public import AhlbergHoffman.A2.PartC.WedgeAux.InnerCone

/-!
# Rooted geodesic wedges

Pathwise statements at a fixed root `x` on the metric event. The exterior reference `E` of a wedge from `R⁻` to `R⁺` with distinct ends lies strictly outside
the counterclockwise interval `[R⁻, R⁺]`: `EndsCCW R⁺ E R⁻`. The wedge is defined on exactly this domain
(`Core/Wedge.lean`): `wedge R⁻ R⁺ E hω hR⁻ hR⁺ hE hext` takes the metric event, the three rays from `x` and
`hext : R⁻ = R⁺ ∨ EndsCCW R⁺ E R⁻` as arguments; the statements pass their own hypotheses (the cyclic
partition statement derives the exterior references from the cyclic order by `endsCCW_finRotate`).

Reading of the outer-cone statement. It is stated in its first alternative ("`Dir(E(x)) \ cl 𝒩 ≠ ∅`"), with
the open arc `𝒩` given as an open set of the plane whose trace on the circle has a connected complement; the
second alternative (disjoint boundary arcs ordered counterclockwise inside `𝒩`) is left to the later
arguments that use it.
-/

@[expose] public section

open Filter Set

namespace AhlbergHoffman.A2.PartC

/-- **Geodesic convexity of wedges**: on the metric event, for every `y` in the
wedge `W_x(R⁻, R⁺)`, the whole geodesic `Geo(x, y)` lies in the wedge. -/
theorem geoSet_subset_wedge {ω : Config} (hω : IsMetricConfig ω) {x : ℤ × ℤ}
    {Rm Rp E : ℕ → ℤ × ℤ} (hRm : Rm ∈ rays ω x) (hRp : Rp ∈ rays ω x) (hE : E ∈ rays ω x)
    (hext : Rm = Rp ∨ EndsCCW Rp E Rm) {y : ℤ × ℤ} (hy : y ∈ wedge Rm Rp E hω hRm hRp hE hext) :
    geoSet ω x y ⊆ wedge Rm Rp E hω hRm hRp hE hext := by
  classical
  intro z hz
  by_contra hzwedge
  rcases mem_geoSet.mp hz with ⟨q, hq, hqz⟩
  obtain ⟨i, ⟨hzi, hi⟩⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hqz
  by_cases heq : Rm = Rp
  · have hyrange : y ∈ range Rm := by
      rw [wedge_of_eq hω hRm hRp hE hext heq] at hy
      exact hy
    obtain ⟨n, hyn⟩ := hyrange
    have hqend : q.getVert q.length = Rm n := by
      simpa only [SimpleGraph.Walk.getVert_length] using hyn.symm
    obtain ⟨-, hprefix⟩ := R418.Trap.walk_eq_ray_of_getVert_eq hω.2.2 hq hRm le_rfl hqend
    have hray : Rm i ∈ wedge Rm Rp E hω hRm hRp hE hext := by
      rw [wedge_of_eq hω hRm hRp hE hext heq]
      exact ⟨i, rfl⟩
    apply hzwedge
    rw [← hzi, hprefix i hi]
    exact hray
  · have hex : EndsCCW Rp E Rm := hext.resolve_left heq
    let W := wedge Rm Rp E hω hRm hRp hE hext
    have hyW : y ∈ W := hy
    have hverts := fun n => ray_vertices_mem_wedge hω hRm hRp hE hext heq n
    let P : ℕ → Prop := fun m => i < m ∧ q.getVert m ∈ W
    have hlast : P q.length := by
      dsimp [P]
      constructor
      · have hneq : i ≠ q.length := by
          intro hEq
          apply hzwedge
          rw [← hzi, hEq, SimpleGraph.Walk.getVert_length]
          exact hyW
        omega
      · simpa only [SimpleGraph.Walk.getVert_length] using hyW
    let hP : ∃ m, P m := ⟨q.length, hlast⟩
    let j := Nat.find hP
    have hjP : P j := Nat.find_spec hP
    have hjle : j ≤ q.length := Nat.find_min' hP hlast
    have hprevW : q.getVert (j - 1) ∉ W := by
      by_cases hprevEq : j - 1 = i
      · intro hmem
        apply hzwedge
        rw [← hzi]
        simpa [hprevEq] using hmem
      · intro hmem
        have hpred : P (j - 1) := by
          dsimp [P]
          exact ⟨by omega, hmem⟩
        have hmin := Nat.find_min' hP hpred
        omega
    have hprevCurve :
        toPlane (q.getVert (j - 1)) ∉ wedgeCurve Rm Rp hω hRm hRp heq := by
      intro hcurve
      obtain ⟨l, hl, hrl | hpl⟩ :=
        (toPlane_mem_wedgeCurve_iff hω hRm hRp heq).mp hcurve
      · apply hprevW
        rw [← hrl]
        exact hverts l |>.1
      · apply hprevW
        rw [← hpl]
        exact hverts l |>.2
    have hprevExt :
        toPlane (q.getVert (j - 1)) ∈ wedgeExterior Rm Rp E hω hRm hRp hE hex := by
      have hiff := mem_wedge_iff_of_notMem_wedgeCurve hω hRm hRp hE (Or.inr hex) heq
        hprevCurve
      by_contra hnot
      apply hprevW
      exact hiff.mpr (Or.inr hnot)
    have hcurrRay : q.getVert j ∈ range Rm ∪ range Rp := by
      by_cases hcurve : toPlane (q.getVert j) ∈ wedgeCurve Rm Rp hω hRm hRp heq
      · obtain ⟨l, hl, hrl | hpl⟩ :=
          (toPlane_mem_wedgeCurve_iff hω hRm hRp heq).mp hcurve
        · exact Or.inl ⟨l, hrl⟩
        · exact Or.inr ⟨l, hpl⟩
      · have hiff := mem_wedge_iff_of_notMem_wedgeCurve hω hRm hRp hE (Or.inr hex) heq
          (z := q.getVert j) hcurve
        rcases hiff.mp hjP.2 with hstem | hnot
        · rcases hstem with ⟨l, hl, hrl⟩
          exact Or.inl ⟨l, hrl⟩
        · have hadj : grid.Adj (q.getVert (j - 1)) (q.getVert j) := by
            convert q.adj_getVert_succ (i := j - 1) (by omega) using 1
            congr 1
            omega
          have hcurrExt := mem_wedgeExterior_of_adj hω hRm hRp hE hex hadj hprevExt hcurve
          exact False.elim (hnot hcurrExt)
    rcases hcurrRay with ⟨l, hl⟩ | ⟨l, hl⟩
    · obtain ⟨-, hprefix⟩ :=
        R418.Trap.walk_eq_ray_of_getVert_eq hω.2.2 hq hRm hjle hl.symm
      apply hzwedge
      rw [← hzi, hprefix i (by omega)]
      exact hverts i |>.1
    · obtain ⟨-, hprefix⟩ :=
        R418.Trap.walk_eq_ray_of_getVert_eq hω.2.2 hq hRp hjle hl.symm
      apply hzwedge
      rw [← hzi, hprefix i (by omega)]
      exact hverts i |>.2

/-- **Additivity of rooted wedges**: on the metric event, rays
`R_0 ≤ R_1 ≤ ⋯ ≤ R_m` (`m ≥ 1`) from `x` ordered counterclockwise away from a common exterior end `E` (for
`i < j`, `R_i = R_j` or `E` lies strictly counterclockwise after `R_j` and before `R_i`, i.e. `E, R_i, R_j` are
in counterclockwise order) satisfy `W_x(R_0, R_m) = ⋃_j W_x(R_{j−1}, R_j)`, every wedge with exterior
reference `E`. -/
theorem wedge_eq_iUnion {ω : Config} (hω : IsMetricConfig ω) {x : ℤ × ℤ} {m : ℕ} (hm : 1 ≤ m)
    {R : Fin (m + 1) → ℕ → ℤ × ℤ} (hR : ∀ i, R i ∈ rays ω x) {E : ℕ → ℤ × ℤ} (hE : E ∈ rays ω x)
    (hord : ∀ i j : Fin (m + 1), i < j → R i = R j ∨ EndsCCW (R j) E (R i)) :
    wedge (R 0) (R (Fin.last m)) E hω (hR 0) (hR (Fin.last m)) hE
        (hord 0 (Fin.last m) (by simp only [Fin.lt_def, Fin.val_zero, Fin.val_last]; omega)) =
      ⋃ j : Fin m, wedge (R j.castSucc) (R j.succ) E hω (hR j.castSucc) (hR j.succ) hE
        (hord j.castSucc j.succ Fin.castSucc_lt_succ) := by
  classical
  induction m, hm using Nat.le_induction with
  | base =>
    ext z
    simp only [mem_iUnion, Fin.exists_fin_one]
    rfl
  | succ m hm ih =>
    let Q : Fin (m + 1) → ℕ → ℤ × ℤ := fun i => R i.castSucc
    have hQ : ∀ i, Q i ∈ rays ω x := fun i => hR i.castSucc
    have hQord : ∀ i j : Fin (m + 1), i < j → Q i = Q j ∨ EndsCCW (Q j) E (Q i) := by
      intro i j hij
      exact hord i.castSucc j.castSucc hij
    have hp := ih hQ hQord
    let k : Fin (m + 1 + 1) := (Fin.last m).castSucc
    have h0k : (0 : Fin (m + 1 + 1)) < k := by
      change 0 < m
      omega
    have hkLast : k < Fin.last (m + 1) := Fin.castSucc_lt_last (Fin.last m)
    have hsplit := wedge_eq_union hω (hR 0) (hR k) (hR (Fin.last (m + 1))) hE
      (hord 0 k h0k) (hord k (Fin.last (m + 1)) hkLast)
      (hord 0 (Fin.last (m + 1)) (h0k.trans hkLast))
    rw [hsplit]
    rw [Set.iUnion_fin_add_one_eq_iUnion_castSucc]
    have hprefix : wedge (R 0) (R k) E hω (hR 0) (hR k) hE (hord 0 k h0k) =
        ⋃ j : Fin m, wedge (R j.castSucc.castSucc) (R j.succ.castSucc) E hω
          (hR j.castSucc.castSucc) (hR j.succ.castSucc) hE
          (hord j.castSucc.castSucc j.succ.castSucc Fin.castSucc_lt_succ) := hp
    rw [hprefix]
    rfl

/-- **Cyclic partition by wedges**: on the metric event, for `k ≥ 3` rays from
`x` with distinct ends in counterclockwise cyclic order, the wedges between cyclically consecutive rays (each
with the next ray as exterior reference; it is strictly outside the interval, `endsCCW_finRotate`) cover
`ℤ²`. -/
theorem iUnion_wedge_eq_univ {ω : Config} (hω : IsMetricConfig ω) {x : ℤ × ℤ} {k : ℕ} (hk : 3 ≤ k)
    {R : Fin k → ℕ → ℤ × ℤ} (hR : ∀ i, R i ∈ rays ω x)
    (hccw : ∀ i j l : Fin k, i < j → j < l → EndsCCW (R i) (R j) (R l)) :
    ⋃ j : Fin k, wedge (R j) (R (finRotate k j)) (R (finRotate k (finRotate k j))) hω (hR j)
      (hR (finRotate k j)) (hR (finRotate k (finRotate k j))) (Or.inr (endsCCW_finRotate hk hccw j)) =
        univ := by
  classical
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 3 := ⟨k - 3, by omega⟩
  let j0 : Fin (n + 3) := ⟨0, by omega⟩
  let j1 : Fin (n + 3) := ⟨1, by omega⟩
  let jl : Fin (n + 3) := Fin.last (n + 2)
  let a := R j0
  let b := R j1
  let c := R jl
  have h01 : j0 < j1 := by simp [j0, j1]
  have h1l : j1 < jl := by simp only [Fin.lt_def, j1, jl, Fin.val_last]; omega
  have habc : EndsCCW a b c := by
    simpa only [a, b, c] using hccw j0 j1 jl h01 h1l
  have htri := three_wedges_cover hω (hR j0) (hR j1) (hR jl) habc
  have hrot_succ (j : Fin (n + 3)) (hj : j.val < n + 2) :
      finRotate (n + 3) j = ⟨j.val + 1, by omega⟩ := by
    cases j with
    | mk v hv =>
      simpa using (finRotate_of_lt (n := n + 2) (k := v) hj)
  have hrot0 : finRotate (n + 3) j0 = j1 := by
    exact hrot_succ j0 (by omega)
  have hrotLast : finRotate (n + 3) jl = j0 := by
    apply Fin.ext
    rw [finRotate_apply]
    simp [jl, j0]
  let hExtFirst : EndsCCW (R j1) (R jl) (R j0) := habc.rotate
  let hExtFirstDesired : EndsCCW (R j1)
      (R (finRotate (n + 3) (finRotate (n + 3) j0))) (R j0) :=
    endsCCW_finRotate (by omega) hccw j0
  have hExtFirst' : EndsCCW (R (finRotate (n + 3) j0)) (R jl) (R j0) := by
    simpa only [hrot0] using hExtFirst
  have hfirstBoundaryEq :
      wedge (R j0) (R j1) (R jl) hω (hR j0) (hR j1) (hR jl) (Or.inr hExtFirst) =
        wedge (R j0) (R (finRotate (n + 3) j0)) (R jl) hω
          (hR j0) (hR (finRotate (n + 3) j0)) (hR jl) (Or.inr hExtFirst') :=
    wedge_eq_of_boundary_eq hω (hR j0) (hR j0) (hR j1) (hR (finRotate (n + 3) j0))
      (hR jl) rfl (congrArg R hrot0.symm) hExtFirst hExtFirst'
  have hfirstExtEq :
      wedge (R j0) (R (finRotate (n + 3) j0)) (R jl) hω
          (hR j0) (hR (finRotate (n + 3) j0)) (hR jl) (Or.inr hExtFirst') =
        wedge (R j0) (R (finRotate (n + 3) j0))
          (R (finRotate (n + 3) (finRotate (n + 3) j0))) hω
          (hR j0) (hR (finRotate (n + 3) j0))
          (hR (finRotate (n + 3) (finRotate (n + 3) j0))) (Or.inr hExtFirstDesired) :=
    wedge_eq_of_exterior hω (hR j0) (hR (finRotate (n + 3) j0)) (hR jl)
      (hR (finRotate (n + 3) (finRotate (n + 3) j0))) hExtFirst' hExtFirstDesired
  have hfirstEq := hfirstBoundaryEq.trans hfirstExtEq
  have hm : 1 ≤ n + 1 := by omega
  let idx (i : Fin (n + 2)) : Fin (n + 3) := ⟨i.val + 1, by omega⟩
  let S : Fin (n + 2) → ℕ → ℤ × ℤ := fun i => R (idx i)
  have hS : ∀ i, S i ∈ rays ω x := fun i => hR (idx i)
  have hS0 : S 0 = b := by
    apply congrArg R
    apply Fin.ext
    rfl
  have hSl : S (Fin.last (n + 1)) = c := by
    apply congrArg R
    apply Fin.ext
    rfl
  have hSext : ∀ i j : Fin (n + 2), i < j → EndsCCW (S j) a (S i) := by
    intro i j hij
    have hijv : i.val < j.val := Fin.lt_def.mp hij
    have h0i : j0 < idx i := by
      simp only [Fin.lt_def, j0, idx]
      omega
    have hij' : idx i < idx j := by
      simp only [Fin.lt_def, idx]
      omega
    exact ((hccw j0 (idx i) (idx j) h0i hij').rotate.rotate)
  have hSord : ∀ i j : Fin (n + 2), i < j →
      S i = S j ∨ EndsCCW (S j) a (S i) := by
    intro i j hij
    exact Or.inr (hSext i j hij)
  have hadd := wedge_eq_iUnion hω hm hS (hR j0) hSord
  have hmidBoundaryEq :
      wedge b c (R j0) hω (hR j1) (hR jl) (hR j0) (Or.inr habc.rotate.rotate) =
        wedge (S 0) (S (Fin.last (n + 1))) (R j0) hω
          (hS 0) (hS (Fin.last (n + 1))) (hR j0)
          (Or.inr (hSext 0 (Fin.last (n + 1)) (by simp [Fin.lt_def]))) :=
    wedge_eq_of_boundary_eq hω (hR j1) (hS 0) (hR jl) (hS (Fin.last (n + 1)))
      (hR j0) hS0.symm hSl.symm habc.rotate.rotate
      (hSext 0 (Fin.last (n + 1)) (by simp [Fin.lt_def]))
  have hmidAdd :
      wedge b c a hω (hR j1) (hR jl) (hR j0) (Or.inr habc.rotate.rotate) =
        ⋃ i : Fin (n + 1), wedge (S i.castSucc) (S i.succ) (R j0) hω
          (hS i.castSucc) (hS i.succ) (hR j0)
          (Or.inr (hSext i.castSucc i.succ Fin.castSucc_lt_succ)) :=
    hmidBoundaryEq.trans hadd
  have hExtLastTarget : EndsCCW (R (finRotate (n + 3) jl)) (R j1) (R jl) := by
    simpa only [hrotLast] using habc
  have hExtLastDesired := endsCCW_finRotate (by omega) hccw jl
  have hlastBoundaryEq :
      wedge c a b hω (hR jl) (hR j0) (hR j1) (Or.inr habc) =
        wedge (R jl) (R (finRotate (n + 3) jl)) (R j1) hω
          (hR jl) (hR (finRotate (n + 3) jl)) (hR j1) (Or.inr hExtLastTarget) :=
    wedge_eq_of_boundary_eq hω (hR jl) (hR jl) (hR j0) (hR (finRotate (n + 3) jl))
      (hR j1) rfl (congrArg R hrotLast.symm) habc hExtLastTarget
  have hlastExtEq :
      wedge (R jl) (R (finRotate (n + 3) jl)) (R j1) hω
          (hR jl) (hR (finRotate (n + 3) jl)) (hR j1) (Or.inr hExtLastTarget) =
        wedge (R jl) (R (finRotate (n + 3) jl))
          (R (finRotate (n + 3) (finRotate (n + 3) jl))) hω
          (hR jl) (hR (finRotate (n + 3) jl))
          (hR (finRotate (n + 3) (finRotate (n + 3) jl)))
          (Or.inr hExtLastDesired) :=
    wedge_eq_of_exterior hω (hR jl) (hR (finRotate (n + 3) jl)) (hR j1)
      (hR (finRotate (n + 3) (finRotate (n + 3) jl))) hExtLastTarget hExtLastDesired
  have hlastEq := hlastBoundaryEq.trans hlastExtEq
  ext z
  constructor
  · intro _
    exact mem_univ z
  · intro _
    have hzcoarse : z ∈
        wedge a b c hω (hR j0) (hR j1) (hR jl) (Or.inr habc.rotate) ∪
          wedge b c a hω (hR j1) (hR jl) (hR j0) (Or.inr habc.rotate.rotate) ∪
          wedge c a b hω (hR jl) (hR j0) (hR j1) (Or.inr habc) := by
      rw [htri]
      exact mem_univ z
    simp only [mem_union] at hzcoarse
    rcases hzcoarse with hzAB | hzC
    · rcases hzAB with hzA | hzB
      · rw [hfirstEq] at hzA
        exact Set.mem_iUnion.mpr ⟨j0, hzA⟩
      · rw [hmidAdd] at hzB
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hzB
        let j : Fin (n + 3) := idx i.castSucc
        have hjrot : finRotate (n + 3) j = idx i.succ := by
          have hjbound : j.val < n + 2 := by
            change (idx i.castSucc).val < n + 2
            simp only [idx, Fin.val_castSucc]
            omega
          simpa [j, idx, Fin.val_castSucc, Fin.val_succ] using hrot_succ j hjbound
        have hleft : S i.castSucc = R j := rfl
        have hright : S i.succ = R (finRotate (n + 3) j) := by
          rw [hjrot]
        have h0j : j0 < j := by
          simp only [Fin.lt_def, j0]
          change 0 < (idx i.castSucc).val
          simp only [idx, Fin.val_castSucc]
          omega
        have hjnext : j < finRotate (n + 3) j := by
          rw [hjrot]
          simp only [Fin.lt_def, j]
          simp only [idx, Fin.val_castSucc, Fin.val_succ]
          omega
        have hExtMid : EndsCCW (R (finRotate (n + 3) j)) (R j0) (R j) :=
          (hccw j0 j (finRotate (n + 3) j) h0j hjnext).rotate.rotate
        have hExtMidDesired := endsCCW_finRotate (by omega) hccw j
        have hmidEq := wedge_eq_of_exterior hω (hR j) (hR (finRotate (n + 3) j))
          (hR j0) (hR (finRotate (n + 3) (finRotate (n + 3) j))) hExtMid
          hExtMidDesired
        have hmidBoundaryEq := wedge_eq_of_boundary_eq hω (hS i.castSucc) (hR j)
          (hS i.succ) (hR (finRotate (n + 3) j)) (hR j0) hleft hright
          (hSext i.castSucc i.succ Fin.castSucc_lt_succ) hExtMid
        rw [hmidBoundaryEq.trans hmidEq] at hi
        exact Set.mem_iUnion.mpr ⟨j, hi⟩
    · rw [hlastEq] at hzC
      exact Set.mem_iUnion.mpr ⟨jl, hzC⟩

/-- **Outer cone of a wedge**: on the metric event, if the directions of `R⁻`
and `R⁺` lie in an open set `𝒩` whose complement on the unit circle is connected, and some direction of `E`
is outside the closure of `𝒩`, then far points of the wedge have their directions in `𝒩`. -/
theorem exists_wedge_dir_mem {ω : Config} (hω : IsMetricConfig ω) {x : ℤ × ℤ}
    {Rm Rp E : ℕ → ℤ × ℤ} (hRm : Rm ∈ rays ω x) (hRp : Rp ∈ rays ω x) (hE : E ∈ rays ω x)
    (hext : EndsCCW Rp E Rm) {N : Set Plane} (hNo : IsOpen N)
    (hNc : IsConnected (Metric.sphere (0 : Plane) 1 \ N)) (hm : dir Rm ⊆ N) (hp : dir Rp ⊆ N)
    (hEN : ∃ e ∈ dir E, e ∉ closure N) :
    ∃ R : ℝ, ∀ z ∈ wedge Rm Rp E hω hRm hRp hE (Or.inr hext), R < ‖toPlane (z - x)‖ →
      unitDir (z - x) ∈ N := by
  exact exists_wedge_dir_mem_aux hω hRm hRp hE hext hNo hNc hm hp hEN

/-- **Inner cone of a wedge**: on the metric event, if the counterclockwise
hull `Â` of `Dir(R⁻)` and `Dir(R⁺)` (their points and the directions strictly counterclockwise between a point
of `Dir(R⁻)` and a point of `Dir(R⁺)`) misses `Dir(E)`, then for every compact set `𝒦` of directions lying
strictly counterclockwise after every point of `Dir(R⁻)` and before every point of `Dir(R⁺)`, far lattice
points with direction in `𝒦` belong to the wedge. Directions are compared as complex numbers by `ArgCCW`. -/
theorem exists_mem_wedge_of_dir {ω : Config} (hω : IsMetricConfig ω) {x : ℤ × ℤ}
    {Rm Rp E : ℕ → ℤ × ℤ} (hRm : Rm ∈ rays ω x) (hRp : Rp ∈ rays ω x) (hE : E ∈ rays ω x)
    (hext : EndsCCW Rp E Rm)
    (hhull : Disjoint (dir E) (dir Rm ∪ dir Rp) ∧ ∀ e ∈ dir E, ∀ a ∈ dir Rm, ∀ b ∈ dir Rp,
      ¬ ArgCCW ⟨a 0, a 1⟩ ⟨e 0, e 1⟩ ⟨b 0, b 1⟩)
    {K : Set Plane} (hKc : IsCompact K) (hKs : K ⊆ Metric.sphere (0 : Plane) 1)
    (hK : ∀ k ∈ K, ∀ a ∈ dir Rm, ∀ b ∈ dir Rp, ArgCCW ⟨a 0, a 1⟩ ⟨k 0, k 1⟩ ⟨b 0, b 1⟩) :
    ∃ R : ℝ, ∀ z : ℤ × ℤ, R < ‖toPlane (z - x)‖ → unitDir (z - x) ∈ K →
      z ∈ wedge Rm Rp E hω hRm hRp hE (Or.inr hext) := by
  exact InnerCone.exists_radius_mem_wedge hω hRm hRp hE hext
    ⟨hhull.1, by simpa only [InnerCone.complexOfPlane_apply] using hhull.2⟩ hKc hKs
    (by simpa only [InnerCone.complexOfPlane_apply] using hK)

/-- **Stem prefix squeezing**: on the metric event, if `R⁻` and `R⁺`
share their first `m` edges and `E` does not, then for every `y` in the wedge with `‖y − x‖_∞ ≥ m`, every
geodesic from `x` to `y` starts with the `m`-edge prefix of `R⁻`. -/
theorem geodesic_prefix_of_mem_wedge {ω : Config} (hω : IsMetricConfig ω) {x : ℤ × ℤ}
    {Rm Rp E : ℕ → ℤ × ℤ} (hRm : Rm ∈ rays ω x) (hRp : Rp ∈ rays ω x) (hE : E ∈ rays ω x)
    (hext : Rm = Rp ∨ EndsCCW Rp E Rm) {m : ℕ} (hm : 1 ≤ m) (hstem : AgreeUpTo Rm Rp m)
    (hEm : ¬ AgreeUpTo E Rm m) {y : ℤ × ℤ} (hy : y ∈ wedge Rm Rp E hω hRm hRp hE hext)
    (hyx : (m : ℤ) ≤ max |(y - x).1| |(y - x).2|) (q : grid.Walk x y) (hq : IsGeodesic ω q) :
    m ≤ q.length ∧ ∀ i ≤ m, q.getVert i = Rm i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hm)
  by_cases heq : Rm = Rp
  · obtain ⟨n, hn⟩ := (wedge_of_eq hω hRm hRp hE hext heq ▸ hy : y ∈ range Rm)
    exact geodesic_prefix_of_eq_ray_vertex hω hRm hn hyx q hq
  · have hex := hext.resolve_left heq
    rcases wedge_subset_of_ne hω hRm hRp hE hext heq hy with hys | hye
    · obtain ⟨n, -, hn⟩ := hys
      exact geodesic_prefix_of_eq_ray_vertex hω hRm hn hyx q hq
    · have hx := toPlane_root_mem_wedgeExterior_of_not_agree hω hRm hRp hE hex hstem hEm
      obtain ⟨j, hj, hjc⟩ := exists_getVert_mem_wedgeCurve hω hRm hRp hE hex q hx hye
      obtain ⟨k, hk, hkm | hkp⟩ :=
        (toPlane_mem_wedgeCurve_iff hω hRm hRp hex.left_ne_right.symm).1 hjc
      · have hmk := le_curve_index_of_agree hstem hk
        obtain ⟨hjk, hpre⟩ := R418.Trap.walk_eq_ray_of_getVert_eq hω.2.2 hq hRm hj hkm.symm
        exact ⟨by omega, fun i hi => hpre i (by omega)⟩
      · have hmk := le_curve_index_of_agree hstem hk
        obtain ⟨hjk, hpre⟩ := R418.Trap.walk_eq_ray_of_getVert_eq hω.2.2 hq hRp hj hkp.symm
        exact ⟨by omega, fun i hi => (hpre i (by omega)).trans (hstem i hi).symm⟩

/-- **Prefix squeezing for an empty gap**: on the metric event, if `R⁻` and
`R⁺` have distinct ends and no ray from `x` has its end strictly between them, then for every `m ≥ 1` there is
a radius beyond which every geodesic from `x` to a wedge point starts with the `m`-edge prefix of `R⁻` or of
`R⁺`. -/
theorem exists_geodesic_prefix_of_empty {ω : Config} (hω : IsMetricConfig ω) {x : ℤ × ℤ}
    {Rm Rp E : ℕ → ℤ × ℤ} (hRm : Rm ∈ rays ω x) (hRp : Rp ∈ rays ω x) (hE : E ∈ rays ω x)
    (hext : EndsCCW Rp E Rm) (hempty : ∀ g ∈ rays ω x, ¬ EndsCCW Rm g Rp) {m : ℕ} (hm : 1 ≤ m) :
    ∃ K₀ : ℕ, ∀ y ∈ wedge Rm Rp E hω hRm hRp hE (Or.inr hext), (K₀ : ℤ) ≤ max |(y - x).1| |(y - x).2| →
      ∀ q : grid.Walk x y, IsGeodesic ω q →
        m ≤ q.length ∧ ((∀ i ≤ m, q.getVert i = Rm i) ∨ ∀ i ≤ m, q.getVert i = Rp i) := by
  classical
  by_contra htarget
  push Not at htarget
  choose y hy hfar q hq hbad using fun n => htarget (n + m)
  have hlen (n : ℕ) : n + m ≤ (q n).length := by
    have hdist := supDist_le_walkLength (q n)
    have hdist' : ((n + m : ℕ) : ℤ) ≤ ((q n).length : ℤ) := (hfar n).trans hdist
    exact_mod_cast hdist'
  have hlenEventually (k : ℕ) : ∀ᶠ n in atTop, k ≤ (q n).length := by
    filter_upwards [eventually_ge_atTop k] with n hn
    exact (by omega : k ≤ n + m).trans (hlen n)
  obtain ⟨g, hg, φ, _, hprefixLimit⟩ :=
    exists_ray_limit_of_long_geodesics y q hq hlenEventually
  have hnoPrefix (n : ℕ) :
      ¬ ((∀ i ≤ m, (q n).getVert i = Rm i) ∨ ∀ i ≤ m, (q n).getVert i = Rp i) := by
    intro h
    have hbad' := hbad n (by have := hlen n; omega)
    rcases h with h | h
    · obtain ⟨i, hi, hneq⟩ := hbad'.1
      exact hneq (h i hi)
    · obtain ⟨i, hi, hneq⟩ := hbad'.2
      exact hneq (h i hi)
  have hRmPrefix : ¬ AgreeUpTo g Rm m := by
    intro h
    obtain ⟨n, hn⟩ := (hprefixLimit m).exists
    apply hnoPrefix (φ n)
    left
    intro i hi
    exact (hn.1 i hi).trans (h i hi)
  have hRpPrefix : ¬ AgreeUpTo g Rp m := by
    intro h
    obtain ⟨n, hn⟩ := (hprefixLimit m).exists
    apply hnoPrefix (φ n)
    right
    intro i hi
    exact (hn.1 i hi).trans (h i hi)
  have hW (k : ℕ) : g k ∈ wedge Rm Rp E hω hRm hRp hE (Or.inr hext) := by
    obtain ⟨n, hn⟩ := (hprefixLimit k).exists
    have hgeoSet : (q (φ n)).getVert k ∈ AhlbergHoffman.A2.geoSet ω x (y (φ n)) := by
      apply AhlbergHoffman.A2.mem_geoSet.mpr
      refine ⟨q (φ n), hq (φ n), ?_⟩
      apply SimpleGraph.Walk.mem_support_iff_exists_getVert.mpr
      exact ⟨k, ⟨rfl, hn.2⟩⟩
    have hvertexWedge :=
      (geoSet_subset_wedge hω hRm hRp hE (Or.inr hext) (hy (φ n))) hgeoSet
    rw [hn.1 k le_rfl] at hvertexWedge
    exact hvertexWedge
  exact empty_wedge_ray_contradiction hω hRm hRp hE hext hempty hg hRmPrefix hRpPrefix hW

end AhlbergHoffman.A2.PartC
