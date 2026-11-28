/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R413.Network.Exterior

/-!
# Star components, the usable set and detours

Fix a set `Bd` of (bad) vertices.

* `starComp Bd u`: the star component of `u` in `Bd` (empty if `u ∉ Bd`);
* `usableSet Bd`: the set `𝒞`, the vertices outside the filled set of every component;
* `fill_subset_fill`, `subset_fill_of_mem`: filled sets of distinct components are nested or
  disjoint;
* `exists_good_detour`: if a walk `γ` joins two vertices of `𝒞` and every component
  meeting `γ` is finite, there is a walk between the same vertices avoiding `Bd`, of length at
  most `|γ| + 8 S(γ)`, all of whose vertices are within sup distance `S(γ) + 1` of `γ`, where
  `S(γ)` is the number of vertices of the components meeting `γ`.
-/

@[expose] public section

open SimpleGraph Set

namespace AhlbergHoffman.R413

open AhlbergHoffman.Planar

variable (Bd : Set (ℤ × ℤ))

/-- The star component of `u` in `Bd`. -/
def starComp (u : ℤ × ℤ) : Set (ℤ × ℤ) :=
  {w | ∃ p : starGraph.Walk u w, ∀ x ∈ p.support, x ∈ Bd}

/-- **The usable set `𝒞`**: the vertices outside the filled set of every component of `Bd`. -/
def usableSet : Set (ℤ × ℤ) := {v | ∀ u ∈ Bd, v ∉ fill (starComp Bd u)}

/-- The union of the components meeting a list of vertices (`S(γ)` counts it). -/
def compsOf (s : List (ℤ × ℤ)) : Set (ℤ × ℤ) := {w | ∃ x ∈ s, x ∈ Bd ∧ w ∈ starComp Bd x}

variable {Bd}

theorem starComp_subset (u : ℤ × ℤ) : starComp Bd u ⊆ Bd := by
  rintro w ⟨p, hp⟩
  exact hp w p.end_mem_support

theorem mem_starComp_self {u : ℤ × ℤ} (hu : u ∈ Bd) : u ∈ starComp Bd u :=
  ⟨Walk.nil, by simpa using hu⟩

theorem starComp_eq_of_mem {u w : ℤ × ℤ} (hw : w ∈ starComp Bd u) :
    starComp Bd w = starComp Bd u := by
  obtain ⟨p, hp⟩ := hw
  ext y
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨p.append q, fun x hx => ?_⟩
    rcases (Walk.mem_support_append_iff p q).1 hx with h | h
    · exact hp x h
    · exact hq x h
  · rintro ⟨q, hq⟩
    refine ⟨p.reverse.append q, fun x hx => ?_⟩
    rcases (Walk.mem_support_append_iff _ q).1 hx with h | h
    · exact hp x (by simpa using h)
    · exact hq x h

theorem mem_starComp_of_adj {u w y : ℤ × ℤ} (hw : w ∈ starComp Bd u) (hy : y ∈ Bd)
    (hwy : starGraph.Adj w y) : y ∈ starComp Bd u := by
  obtain ⟨p, hp⟩ := hw
  refine ⟨p.concat hwy, fun x hx => ?_⟩
  simp only [Walk.support_concat, List.mem_append, List.mem_singleton] at hx
  rcases hx with h | rfl
  · exact hp x h
  · exact hy

theorem starComp_conn {u w : ℤ × ℤ} (hw : w ∈ starComp Bd u) :
    ∃ p : starGraph.Walk u w, ∀ x ∈ p.support, x ∈ starComp Bd u := by
  classical
  obtain ⟨p, hp⟩ := hw
  refine ⟨p, fun x hx => ⟨p.takeUntil x hx, fun y hy => hp y ?_⟩⟩
  exact p.support_takeUntil_subset_support hx hy

theorem starComp_eq_of_inter {u u' w : ℤ × ℤ} (hw : w ∈ starComp Bd u) (hw' : w ∈ starComp Bd u') :
    starComp Bd u = starComp Bd u' := by
  rw [← starComp_eq_of_mem hw, starComp_eq_of_mem hw']

/-- A vertex near a component and outside it is not in `Bd`. -/
theorem notMem_of_near {u b v : ℤ × ℤ} (hb : b ∈ starComp Bd u) (hv : v ∉ starComp Bd u)
    (h1 : |v.1 - b.1| ≤ 1) (h2 : |v.2 - b.2| ≤ 1) : v ∉ Bd := by
  intro hvB
  refine hv (mem_starComp_of_adj hb hvB ⟨?_, ?_, ?_⟩)
  · rintro rfl; exact hv hb
  · rw [abs_sub_comm]; exact h1
  · rw [abs_sub_comm]; exact h2

/-- Two vertices of a component are within sup distance `|B| - 1`. -/
theorem sup_dist_le_of_mem {u w : ℤ × ℤ} (hfin : (starComp Bd u).Finite)
    (hw : w ∈ starComp Bd u) :
    |w.1 - u.1| ≤ (starComp Bd u).ncard - 1 ∧ |w.2 - u.2| ≤ (starComp Bd u).ncard - 1 := by
  classical
  obtain ⟨p, hp⟩ := starComp_conn hw
  set q := p.bypass
  have hq : q.IsPath := p.bypass_isPath
  have hsub : ∀ x ∈ q.support, x ∈ starComp Bd u := fun x hx => hp x (p.support_bypass_subset_support hx)
  have hlen : q.length + 1 ≤ (starComp Bd u).ncard := by
    rw [← Walk.length_support, ← List.toFinset_card_of_nodup hq.support_nodup]
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard (fun x hx => hsub x (by simpa using hx)) hfin
  have hbox := mem_supBox_of_walk q
  simp only [supBox, Finset.mem_Icc, Prod.le_def] at hbox
  constructor <;> rw [abs_le] <;> omega

/-! ### Nested or disjoint -/

/-- If a component meets the filled set of a different component, it lies inside it. -/
theorem subset_fill_of_mem {u u' b : ℤ × ℤ} (hne : starComp Bd u ≠ starComp Bd u')
    (hb : b ∈ starComp Bd u) (hb' : b ∈ fill (starComp Bd u')) :
    starComp Bd u ⊆ fill (starComp Bd u') := by
  -- disjointness and non-adjacency of the two components
  have hdisj : ∀ x ∈ starComp Bd u, x ∉ starComp Bd u' := fun x hx hx' =>
    hne (starComp_eq_of_inter hx hx')
  have hstep : ∀ x y, x ∈ starComp Bd u → y ∈ starComp Bd u → starGraph.Adj x y →
      x ∈ fill (starComp Bd u') → y ∈ fill (starComp Bd u') := by
    intro x y hx hy hxy hxf
    -- a common neighbour, or `y` itself
    have hnn : ∀ c, squareLattice.Adj x c → c ∉ starComp Bd u' := fun c hxc hc => by
      have hcB : c ∈ Bd := starComp_subset u' hc
      have hc' : c ∈ starComp Bd u := mem_starComp_of_adj hx hcB (by
        rw [adj_iff_coord] at hxc
        refine ⟨fun h => ?_, ?_, ?_⟩
        · rw [h] at hxc; omega
        · rw [abs_le]; omega
        · rw [abs_le]; omega)
      exact hdisj c hc' hc
    have hfillstep : ∀ c d, c ∈ fill (starComp Bd u') → squareLattice.Adj c d →
        c ∉ starComp Bd u' → d ∈ fill (starComp Bd u') := fun c d hc hcd hcn hdf =>
      hc (hdf.of_adj hcd hcn)
    obtain ⟨hne', h1, h2⟩ := hxy
    rw [abs_le] at h1 h2
    by_cases hd : x.1 = y.1 ∨ x.2 = y.2
    · have hadj : squareLattice.Adj x y := by
        rw [adj_iff_coord]
        have : x.1 ≠ y.1 ∨ x.2 ≠ y.2 := by
          by_contra hc; push Not at hc; exact hne' (Prod.ext hc.1 hc.2)
        omega
      exact hfillstep x y hxf hadj (hdisj x hx)
    · push Not at hd
      have hxc : squareLattice.Adj x (x.1, y.2) := by rw [adj_iff_coord]; dsimp only; omega
      have hcy : squareLattice.Adj (x.1, y.2) y := by rw [adj_iff_coord]; dsimp only; omega
      exact hfillstep _ y (hfillstep x _ hxf hxc (hdisj x hx)) hcy (hnn _ hxc)
  intro y hy
  obtain ⟨p, hp⟩ := starComp_conn hb
  obtain ⟨q, hq⟩ := starComp_conn hy
  -- walk from `b` to `y` inside the component
  have hwalk : ∀ (x z : ℤ × ℤ) (r : starGraph.Walk x z), (∀ v ∈ r.support, v ∈ starComp Bd u) →
      x ∈ fill (starComp Bd u') → z ∈ fill (starComp Bd u') := by
    intro x z r hr hx
    induction r with
    | nil => exact hx
    | @cons a c d h r ih =>
      exact ih (fun v hv => hr v (by simp [hv]))
        (hstep a c (hr a (by simp)) (hr c (by simp)) h hx)
  exact hwalk b y (p.reverse.append q) (fun v hv => by
    rcases (Walk.mem_support_append_iff _ q).1 hv with h | h
    · exact hp v (by simpa using h)
    · exact hq v h) hb'

/-- **Nesting**: if `B ⊆ fill B'` then `fill B ⊆ fill B'`. -/
theorem fill_subset_fill {S S' : Set (ℤ × ℤ)} (h : S ⊆ fill S') : fill S ⊆ fill S' := by
  intro x hx hesc
  apply hx
  intro n
  obtain ⟨y, w, hn, hw⟩ := hesc n
  have hall := Escapes.of_walk w.reverse hesc (fun v hv => hw v (by simpa using hv))
  exact ⟨y, w, hn, fun v hv hvS => h hvS (hall v (by simpa using hv))⟩

/-! ### Detours -/

theorem exists_getVert_of_mem_take {u v x : ℤ × ℤ} {p : squareLattice.Walk u v} {n : ℕ}
    (hx : x ∈ (p.take n).support) : ∃ k ≤ n, p.getVert k = x := by
  obtain ⟨m, hm, -⟩ := Walk.mem_support_iff_exists_getVert.1 hx
  rw [Walk.take_getVert] at hm
  exact ⟨min n m, min_le_left _ _, hm⟩

theorem exists_getVert_of_mem_drop {u v x : ℤ × ℤ} {p : squareLattice.Walk u v} {n : ℕ}
    (hx : x ∈ (p.drop n).support) : ∃ k, n ≤ k ∧ p.getVert k = x := by
  obtain ⟨m, hm, -⟩ := Walk.mem_support_iff_exists_getVert.1 hx
  rw [Walk.drop_getVert] at hm
  exact ⟨n + m, le_self_add, hm⟩

theorem compsOf_finite {s : List (ℤ × ℤ)} (hfin : ∀ x ∈ s, x ∈ Bd → (starComp Bd x).Finite) :
    (compsOf Bd s).Finite := by
  have : compsOf Bd s ⊆ ⋃ x ∈ {x | x ∈ s ∧ x ∈ Bd}, starComp Bd x := by
    rintro w ⟨x, hx, hxB, hw⟩
    exact mem_biUnion ⟨hx, hxB⟩ hw
  refine Set.Finite.subset (Set.Finite.biUnion ?_ fun x hx => hfin x hx.1 hx.2) this
  exact (s.finite_toSet).subset fun x hx => hx.1

/-- **Detours** around the holes met by a walk between usable vertices. -/
theorem exists_good_detour (N : ℕ) : ∀ {p q : ℤ × ℤ} (γ : squareLattice.Walk p q),
    γ.length ≤ N → p ∈ usableSet Bd → q ∈ usableSet Bd →
    (∀ x ∈ γ.support, x ∈ Bd → (starComp Bd x).Finite) →
    ∃ w : squareLattice.Walk p q, (∀ v ∈ w.support, v ∉ Bd) ∧
      w.length ≤ γ.length + 8 * (compsOf Bd γ.support).ncard ∧
      ∀ v ∈ w.support, ∃ x ∈ γ.support, |v.1 - x.1| ≤ (compsOf Bd γ.support).ncard + 1 ∧
        |v.2 - x.2| ≤ (compsOf Bd γ.support).ncard + 1 := by
  classical
  induction N with
  | zero =>
    intro p q γ hN hp hq hfin
    have hγ : γ.length = 0 := by omega
    refine ⟨γ, fun v hv hvB => ?_, by omega,
      fun v hv => ⟨v, hv, by simp; positivity, by simp; positivity⟩⟩
    have hv' : v = p := by
      rw [Walk.mem_support_iff_exists_getVert] at hv
      obtain ⟨n, rfl, hn⟩ := hv
      have : n = 0 := by omega
      rw [this, Walk.getVert_zero]
    subst hv'
    exact hp v hvB (subset_fill _ (mem_starComp_self hvB))
  | succ N ih =>
    intro p q γ hN hp hq hfin
    have hAfin := compsOf_finite hfin
    by_cases hgood : ∀ x ∈ γ.support, x ∉ Bd
    · exact ⟨γ, hgood, by omega, fun v hv => ⟨v, hv, by simp; positivity, by simp; positivity⟩⟩
    push Not at hgood
    obtain ⟨x₁, hx₁, hx₁B⟩ := hgood
    have hexi : ∃ i, i ≤ γ.length ∧ γ.getVert i ∈ Bd := by
      obtain ⟨n, hn, hnl⟩ := Walk.mem_support_iff_exists_getVert.1 hx₁
      exact ⟨n, hnl, hn ▸ hx₁B⟩
    set i := Nat.find hexi with hi
    have hil : i ≤ γ.length := (Nat.find_spec hexi).1
    have hu : γ.getVert i ∈ Bd := (Nat.find_spec hexi).2
    have hmin : ∀ k < i, γ.getVert k ∉ Bd := fun k hk hkB =>
      Nat.find_min hexi hk ⟨by omega, hkB⟩
    set u := γ.getVert i with hudef
    set B := starComp Bd u with hB
    have huγ : u ∈ γ.support := γ.getVert_mem_support i
    have hBfin : B.Finite := hfin u huγ hu
    have huB : u ∈ B := mem_starComp_self hu
    -- the prefix lies outside every filled set
    have hpre : ∀ k < i, ∀ u' ∈ Bd, γ.getVert k ∉ fill (starComp Bd u') := by
      intro k
      induction k with
      | zero => intro _ u' hu'; rw [Walk.getVert_zero]; exact hp u' hu'
      | succ k ihk =>
        intro hk u' hu' hmem
        have h1 := ihk (by omega) u' hu'
        have hadj := γ.adj_getVert_succ (show k < γ.length by omega)
        exact hmin (k + 1) hk (starComp_subset u'
          (mem_of_mem_fill_of_notMem_fill hmem h1 hadj.symm))
    -- entrance
    have hexi₀ : ∃ k, γ.getVert k ∈ fill B := ⟨i, subset_fill _ huB⟩
    set i₀ := Nat.find hexi₀ with hi₀
    have hi₀i : i₀ ≤ i := Nat.find_min' hexi₀ (subset_fill _ huB)
    have hi₀pos : i₀ ≠ 0 := by
      intro h0
      have := Nat.find_spec hexi₀
      rw [← hi₀, h0, Walk.getVert_zero] at this
      exact hp u hu this
    have hin : γ.getVert i₀ ∈ fill B := Nat.find_spec hexi₀
    have hout : γ.getVert (i₀ - 1) ∉ fill B := Nat.find_min hexi₀ (by omega)
    have hadj₀ : squareLattice.Adj (γ.getVert (i₀ - 1)) (γ.getVert i₀) := by
      have := γ.adj_getVert_succ (show i₀ - 1 < γ.length by omega)
      rwa [show i₀ - 1 + 1 = i₀ by omega] at this
    -- exit
    set j₀ := Nat.findGreatest (fun k => γ.getVert k ∈ fill B) γ.length with hj₀
    have hij₀ : i ≤ j₀ := Nat.le_findGreatest hil (subset_fill _ huB)
    have hj₀in : γ.getVert j₀ ∈ fill B :=
      Nat.findGreatest_spec (P := fun k => γ.getVert k ∈ fill B) hil (subset_fill _ huB)
    have hj₀l : j₀ < γ.length := by
      have hle : j₀ ≤ γ.length := Nat.findGreatest_le _
      refine lt_of_le_of_ne hle fun h => ?_
      rw [h, Walk.getVert_length] at hj₀in
      exact hq u hu hj₀in
    have hafter : ∀ k, j₀ < k → γ.getVert k ∉ fill B := by
      intro k hk
      rcases le_or_gt k γ.length with hkl | hkl
      · exact Nat.findGreatest_is_greatest hk hkl
      · rw [Walk.getVert_of_length_le γ hkl.le]; exact hq u hu
    have hadj₁ : squareLattice.Adj (γ.getVert j₀) (γ.getVert (j₀ + 1)) := γ.adj_getVert_succ hj₀l
    -- the exterior walk
    have hconn : ∀ b ∈ B, ∃ w : starGraph.Walk u b, ∀ y ∈ w.support, y ∈ B :=
      fun b hb => starComp_conn hb
    obtain ⟨ext, hextl, hexts⟩ := exists_exterior_walk hBfin hconn
      (x := (γ.getVert i₀, γ.getVert (i₀ - 1))) (y := (γ.getVert j₀, γ.getVert (j₀ + 1)))
      ⟨hin, hout, hadj₀.symm⟩ ⟨hj₀in, hafter _ (by omega), hadj₁⟩
    -- the exit vertex is usable
    have hfB : γ.getVert j₀ ∈ B :=
      mem_of_mem_fill_of_notMem_fill hj₀in (hafter _ (by omega)) hadj₁
    have heB : γ.getVert i₀ ∈ B := mem_of_mem_fill_of_notMem_fill hin hout hadj₀.symm
    have hfpB : γ.getVert (j₀ + 1) ∉ Bd := by
      have h1 := adj_iff_coord.1 hadj₁
      exact notMem_of_near hfB (fun h => hafter _ (by omega) (subset_fill _ h))
        (by rw [abs_le]; omega) (by rw [abs_le]; omega)
    have hfp : γ.getVert (j₀ + 1) ∈ usableSet Bd := by
      intro u' hu' hmem
      by_cases hBB : B = starComp Bd u'
      · rw [← hBB] at hmem; exact hafter _ (by omega) hmem
      · have hf' : γ.getVert j₀ ∈ fill (starComp Bd u') := fun hesc =>
          hmem (hesc.of_adj hadj₁.symm (fun h => hfpB (starComp_subset u' h)))
        have hsub := subset_fill_of_mem hBB hfB hf'
        have he' := hsub heB
        have hem := hpre (i₀ - 1) (by omega) u' hu'
        have := mem_of_mem_fill_of_notMem_fill he' hem hadj₀.symm
        exact hBB (starComp_eq_of_inter heB this)
    -- the rest of the walk
    set suf := γ.drop (j₀ + 1) with hsuf
    have hsufl : suf.length ≤ N := by rw [hsuf, Walk.drop_length]; omega
    have hsufγ : ∀ x ∈ suf.support, ∃ k, j₀ + 1 ≤ k ∧ γ.getVert k = x :=
      fun x hx => exists_getVert_of_mem_drop hx
    have hsuffin : ∀ x ∈ suf.support, x ∈ Bd → (starComp Bd x).Finite := fun x hx hxB => by
      obtain ⟨k, -, rfl⟩ := hsufγ x hx
      exact hfin _ (γ.getVert_mem_support k) hxB
    obtain ⟨ws, hws1, hws2, hws3⟩ := ih suf hsufl hfp hq hsuffin
    set pre := γ.take (i₀ - 1) with hpre_def
    -- counting
    have hAsfin := compsOf_finite hsuffin
    have hBA : B ⊆ compsOf Bd γ.support := fun w hw => ⟨u, huγ, hu, hw⟩
    have hAsA : compsOf Bd suf.support ⊆ compsOf Bd γ.support := by
      rintro w ⟨x, hx, hxB, hw⟩
      obtain ⟨k, -, rfl⟩ := hsufγ x hx
      exact ⟨_, γ.getVert_mem_support k, hxB, hw⟩
    have hdisj : Disjoint B (compsOf Bd suf.support) := by
      rw [Set.disjoint_left]
      rintro w hwB ⟨x, hx, hxB, hw⟩
      obtain ⟨k, hk, rfl⟩ := hsufγ x hx
      have heq := starComp_eq_of_inter hwB hw
      exact hafter k (by omega) (subset_fill _ (by rw [hB, heq]; exact mem_starComp_self hxB))
    have hcount : B.ncard + (compsOf Bd suf.support).ncard ≤ (compsOf Bd γ.support).ncard := by
      rw [← Set.ncard_union_eq hdisj hBfin hAsfin]
      exact Set.ncard_le_ncard (Set.union_subset hBA hAsA) hAfin
    have hBcard : hBfin.toFinset.card = B.ncard := (Set.ncard_eq_toFinset_card B hBfin).symm
    have hsufγl : suf.length = γ.length - (j₀ + 1) := by rw [hsuf, Walk.drop_length]
    have hprel : pre.length = i₀ - 1 := by rw [hpre_def, Walk.take_length]; omega
    refine ⟨pre.append (ext.append ws), fun v hv => ?_, ?_, fun v hv => ?_⟩
    · rcases (Walk.mem_support_append_iff _ _).1 hv with h | h
      · obtain ⟨k, hk, rfl⟩ := exists_getVert_of_mem_take h
        exact hmin k (by omega)
      · rcases (Walk.mem_support_append_iff _ _).1 h with h | h
        · obtain ⟨h1, c, hc, h2, h3⟩ := hexts v h
          exact notMem_of_near hc (fun hv' => h1 (subset_fill _ hv')) h2 h3
        · exact hws1 v h
    · rw [Walk.length_append, Walk.length_append, hprel]
      rw [hBcard] at hextl
      rw [hsufγl] at hws2
      omega
    · rcases (Walk.mem_support_append_iff _ _).1 hv with h | h
      · obtain ⟨k, -, rfl⟩ := exists_getVert_of_mem_take h
        exact ⟨_, γ.getVert_mem_support k, by simp; positivity, by simp; positivity⟩
      · rcases (Walk.mem_support_append_iff _ _).1 h with h | h
        · obtain ⟨-, c, hc, h2, h3⟩ := hexts v h
          obtain ⟨d1, d2⟩ := sup_dist_le_of_mem hBfin hc
          have e : ((starComp Bd u).ncard : ℤ) = (B.ncard : ℤ) := rfl
          rw [e] at d1 d2
          have hBA' : (B.ncard : ℤ) ≤ (compsOf Bd γ.support).ncard := by exact_mod_cast (by omega)
          refine ⟨u, huγ, ?_, ?_⟩
          · rw [abs_le] at h2 d1 ⊢; constructor <;> omega
          · rw [abs_le] at h3 d2 ⊢; constructor <;> omega
        · obtain ⟨x, hx, h1, h2⟩ := hws3 v h
          obtain ⟨k, -, rfl⟩ := hsufγ x hx
          have hle : ((compsOf Bd suf.support).ncard : ℤ) ≤ (compsOf Bd γ.support).ncard := by
            exact_mod_cast (by omega)
          exact ⟨_, γ.getVert_mem_support k, by omega, by omega⟩

end AhlbergHoffman.R413
