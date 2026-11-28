/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R413.Network.Detour

/-!
# Small holes: runs outside `𝒞`, exits, and the local test `U_h`

`SmallAt Bd h v`: every component of `Bd` whose filled set contains `v` is finite with at most
`h` vertices. Its filled set then lies in the sup ball of radius `h - 1` about any of its vertices.

* `exists_maxHole`: if `v ∉ 𝒞` and `SmallAt Bd h v`, among the filled sets containing `v` there is
  one of maximal cardinality (the maximal holes);
* `run_near`: a walk from `v` all of whose vertices lie outside `𝒞` stays within sup
  distance `2h` of `v`;
* `exists_exit`: moving from `v` in a coordinate direction, a vertex of `𝒞` is
  reached within `2h` steps;
* `mem_usableSet_of_uTest`, `uTest_of_mem_usableSet`: under small holes, `v ∈ 𝒞`
  if and only if `v` passes the local test `U_R`: a walk avoiding `Bd` from `v` to sup distance
  `R` inside the sup ball of radius `R` about `v`, for `R ≥ 2h`.
-/

@[expose] public section

open SimpleGraph Set

namespace AhlbergHoffman.R413

open AhlbergHoffman.Planar

variable {Bd : Set (ℤ × ℤ)}

variable (Bd) in
/-- Every component of `Bd` whose filled set contains `v` is finite with at most `h` vertices. -/
def SmallAt (h : ℕ) (v : ℤ × ℤ) : Prop :=
  ∀ u ∈ Bd, v ∈ fill (starComp Bd u) → (starComp Bd u).Finite ∧ (starComp Bd u).ncard ≤ h

/-- The filled set of a finite component lies in the sup ball of radius `|B| - 1` about any of its
vertices. -/
theorem near_of_mem_fill {u b x : ℤ × ℤ} (hfin : (starComp Bd u).Finite)
    (hb : b ∈ starComp Bd u) (hx : x ∈ fill (starComp Bd u)) :
    |x.1 - b.1| ≤ (starComp Bd u).ncard - 1 ∧ |x.2 - b.2| ≤ (starComp Bd u).ncard - 1 := by
  have hbox : ∀ y ∈ starComp Bd u, b.1 - ((starComp Bd u).ncard - 1) ≤ y.1 ∧
      y.1 ≤ b.1 + ((starComp Bd u).ncard - 1) ∧ b.2 - ((starComp Bd u).ncard - 1) ≤ y.2 ∧
      y.2 ≤ b.2 + ((starComp Bd u).ncard - 1) := by
    intro y hy
    rw [← starComp_eq_of_mem hb] at hy hfin ⊢
    obtain ⟨h1, h2⟩ := sup_dist_le_of_mem hfin hy
    rw [abs_le] at h1 h2
    omega
  have := fill_subset_box (a := (b.1 - ((starComp Bd u).ncard - 1),
    b.2 - ((starComp Bd u).ncard - 1))) (c := (b.1 + ((starComp Bd u).ncard - 1),
    b.2 + ((starComp Bd u).ncard - 1))) hbox hx
  simp only at this
  constructor <;> rw [abs_le] <;> omega

theorem fill_finite {u : ℤ × ℤ} (hu : u ∈ Bd) (hfin : (starComp Bd u).Finite) :
    (fill (starComp Bd u)).Finite := by
  refine ((Finset.Icc (u.1 - (starComp Bd u).ncard, u.2 - (starComp Bd u).ncard)
    (u.1 + (starComp Bd u).ncard, u.2 + (starComp Bd u).ncard)).finite_toSet).subset ?_
  intro x hx
  obtain ⟨h1, h2⟩ := near_of_mem_fill hfin (mem_starComp_self hu) hx
  rw [abs_le] at h1 h2
  simp only [Finset.coe_Icc, mem_Icc, Prod.le_def]
  omega

/-- A filled set containing `v`, of maximal cardinality. -/
theorem exists_maxHole {h : ℕ} {v : ℤ × ℤ} (hsm : SmallAt Bd h v) (hv : v ∉ usableSet Bd) :
    ∃ u ∈ Bd, v ∈ fill (starComp Bd u) ∧ ∀ u' ∈ Bd, v ∈ fill (starComp Bd u') →
      (fill (starComp Bd u')).ncard ≤ (fill (starComp Bd u)).ncard := by
  classical
  simp only [usableSet, mem_ofPred_eq, not_forall, not_not] at hv
  obtain ⟨u₀, hu₀, hv₀⟩ := hv
  set T : Finset (ℤ × ℤ) := (supBox v h).filter fun b => b ∈ Bd ∧ v ∈ fill (starComp Bd b)
    with hT
  have hu₀T : u₀ ∈ T := by
    simp only [hT, Finset.mem_filter, supBox, Finset.mem_Icc, Prod.le_def]
    obtain ⟨hf, hc⟩ := hsm u₀ hu₀ hv₀
    obtain ⟨h1, h2⟩ := near_of_mem_fill hf (mem_starComp_self hu₀) hv₀
    rw [abs_le] at h1 h2
    refine ⟨⟨⟨by omega, by omega⟩, by omega, by omega⟩, hu₀, hv₀⟩
  obtain ⟨u, huT, hmax⟩ := T.exists_max_image (fun b => (fill (starComp Bd b)).ncard) ⟨u₀, hu₀T⟩
  simp only [hT, Finset.mem_filter] at huT
  refine ⟨u, huT.2.1, huT.2.2, fun u' hu' hv' => ?_⟩
  -- a vertex of the component of `u'` near `v`
  obtain ⟨hf', hc'⟩ := hsm u' hu' hv'
  obtain ⟨h1, h2⟩ := near_of_mem_fill hf' (mem_starComp_self hu') hv'
  rw [abs_le] at h1 h2
  have hu'T : u' ∈ T := by
    simp only [hT, Finset.mem_filter, supBox, Finset.mem_Icc, Prod.le_def]
    exact ⟨⟨⟨by omega, by omega⟩, by omega, by omega⟩, hu', hv'⟩
  exact hmax u' hu'T

/-- Leaving a maximal hole leads into `𝒞` (distinct maximal holes are not adjacent). -/
theorem mem_usableSet_of_exit {h : ℕ} {v u x y : ℤ × ℤ} (hsm : SmallAt Bd h v)
    (hv : v ∈ fill (starComp Bd u))
    (hmax : ∀ u' ∈ Bd, v ∈ fill (starComp Bd u') →
      (fill (starComp Bd u')).ncard ≤ (fill (starComp Bd u)).ncard)
    (hx : x ∈ fill (starComp Bd u)) (hy : y ∉ fill (starComp Bd u))
    (hxy : squareLattice.Adj x y) : y ∈ usableSet Bd := by
  have hxB := mem_of_mem_fill_of_notMem_fill hx hy hxy
  have hyB : y ∉ Bd := by
    have := adj_iff_coord.1 hxy
    exact notMem_of_near hxB (fun h => hy (subset_fill _ h)) (by rw [abs_le]; omega)
      (by rw [abs_le]; omega)
  intro u' hu' hmem
  by_cases hBB : starComp Bd u = starComp Bd u'
  · rw [← hBB] at hmem; exact hy hmem
  have hx' : x ∈ fill (starComp Bd u') := fun hesc =>
    hmem (hesc.of_adj hxy.symm (fun h => hyB (starComp_subset u' h)))
  have hsub := fill_subset_fill (subset_fill_of_mem hBB hxB hx')
  have hv' := hsub hv
  obtain ⟨hf', -⟩ := hsm u' hu' hv'
  have hlt : (fill (starComp Bd u)).ncard < (fill (starComp Bd u')).ncard :=
    Set.ncard_lt_ncard (ssubset_of_subset_of_ne hsub fun heq => hy (heq ▸ hmem))
      (fill_finite hu' hf')
  exact absurd (hmax u' hu' hv') (not_le.2 hlt)

/-- A walk from `v` all of whose vertices lie outside `𝒞` stays in the maximal
hole of `v`, hence within sup distance `2h` of `v`. -/
theorem run_near {h : ℕ} {v z : ℤ × ℤ} (hsm : SmallAt Bd h v) (P : squareLattice.Walk v z)
    (hP : ∀ x ∈ P.support, x ∉ usableSet Bd) :
    ∀ x ∈ P.support, |x.1 - v.1| ≤ 2 * h ∧ |x.2 - v.2| ≤ 2 * h := by
  obtain ⟨u, hu, hv, hmax⟩ := exists_maxHole hsm (hP v P.start_mem_support)
  obtain ⟨hf, hc⟩ := hsm u hu hv
  -- the whole walk stays in the maximal hole
  have hin : ∀ x ∈ P.support, x ∈ fill (starComp Bd u) := by
    have key : ∀ (a b : ℤ × ℤ) (Q : squareLattice.Walk a b), (∀ x ∈ Q.support, x ∉ usableSet Bd) →
        a ∈ fill (starComp Bd u) → ∀ x ∈ Q.support, x ∈ fill (starComp Bd u) := by
      intro a b Q hQ ha
      induction Q with
      | nil => intro x hx; simp at hx; rw [hx]; exact ha
      | @cons a c d hac Q ih =>
        have hc : c ∈ fill (starComp Bd u) := by
          by_contra hcn
          exact hQ c (by simp) (mem_usableSet_of_exit hsm hv hmax ha hcn hac)
        intro x hx
        rw [Walk.support_cons, List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact ha
        · exact ih (fun y hy => hQ y (by simp [hy])) hc x hx
    exact key v z P hP hv
  intro x hx
  obtain ⟨h1, h2⟩ := near_of_mem_fill hf (mem_starComp_self hu) (hin x hx)
  obtain ⟨h3, h4⟩ := near_of_mem_fill hf (mem_starComp_self hu) hv
  rw [abs_le] at h1 h2 h3 h4
  refine ⟨?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> omega

/-- Moving from `v` in a coordinate direction `e`, a vertex of `𝒞` is reached
within `2h` steps. -/
theorem exists_exit {h : ℕ} {v e : ℤ × ℤ} (he : squareLattice.Adj 0 e) (hsm : SmallAt Bd h v) :
    ∃ t : ℕ, t ≤ 2 * h ∧ v + (t : ℤ) • e ∈ usableSet Bd := by
  classical
  by_cases hv : v ∈ usableSet Bd
  · exact ⟨0, by omega, by simpa using hv⟩
  obtain ⟨u, hu, hvf, hmax⟩ := exists_maxHole hsm hv
  obtain ⟨hf, hc⟩ := hsm u hu hvf
  have he' := adj_iff_coord.1 he
  simp only [Prod.fst_zero, Prod.snd_zero] at he'
  -- the points along the ray leave the hole
  have hex : ∃ t : ℕ, v + (t : ℤ) • e ∉ fill (starComp Bd u) := by
    refine ⟨2 * h, fun hmem => ?_⟩
    obtain ⟨h1, h2⟩ := near_of_mem_fill hf (mem_starComp_self hu) hmem
    obtain ⟨h3, h4⟩ := near_of_mem_fill hf (mem_starComp_self hu) hvf
    rw [abs_le] at h1 h2 h3 h4
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
    rcases he' with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1] at h1 <;>
      rw [e2] at h2 <;> push_cast at h1 h2 <;> omega
  set t₁ := Nat.find hex with ht₁
  have ht₁pos : t₁ ≠ 0 := by
    intro h0
    have := Nat.find_spec hex
    rw [← ht₁, h0] at this
    exact this (by simpa using hvf)
  have hin : v + ((t₁ - 1 : ℕ) : ℤ) • e ∈ fill (starComp Bd u) :=
    not_not.1 (Nat.find_min hex (by omega))
  have hout : v + (t₁ : ℤ) • e ∉ fill (starComp Bd u) := Nat.find_spec hex
  have hadj : squareLattice.Adj (v + ((t₁ - 1 : ℕ) : ℤ) • e) (v + (t₁ : ℤ) • e) := by
    rw [adj_iff_coord]
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    have : ((t₁ - 1 : ℕ) : ℤ) = (t₁ : ℤ) - 1 := by omega
    rw [this]
    rcases he' with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2] <;> omega
  refine ⟨t₁, ?_, mem_usableSet_of_exit hsm hvf hmax hin hout hadj⟩
  -- the exit time is at most `2h`
  by_contra hlt
  push Not at hlt
  have hmem : v + (((2 * h : ℕ)) : ℤ) • e ∈ fill (starComp Bd u) :=
    not_not.1 (Nat.find_min hex hlt)
  obtain ⟨h1, h2⟩ := near_of_mem_fill hf (mem_starComp_self hu) hmem
  obtain ⟨h3, h4⟩ := near_of_mem_fill hf (mem_starComp_self hu) hvf
  rw [abs_le] at h1 h2 h3 h4
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
  rcases he' with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1] at h1 <;>
    rw [e2] at h2 <;> push_cast at h1 h2 <;> omega

/-! ### The local test `U_R` -/

variable (Bd) in
/-- **The local test `U_R`**: a walk avoiding `Bd` from `v` to sup distance `R` from `v`,
inside the sup ball of radius `R` about `v`. -/
def UTest (R : ℕ) (v : ℤ × ℤ) : Prop :=
  ∃ (w : ℤ × ℤ) (p : squareLattice.Walk v w), (R : ℤ) ≤ max |w.1 - v.1| |w.2 - v.2| ∧
    ∀ x ∈ p.support, x ∉ Bd ∧ |x.1 - v.1| ≤ R ∧ |x.2 - v.2| ≤ R

/-- A walk from a filled set to its outside meets the set. -/
theorem exists_mem_of_exit {S : Set (ℤ × ℤ)} {a b : ℤ × ℤ} (Q : squareLattice.Walk a b)
    (ha : a ∈ fill S) (hb : b ∉ fill S) : ∃ x ∈ Q.support, x ∈ S := by
  induction Q with
  | nil => exact absurd ha hb
  | @cons a c d hac Q ih =>
    by_cases hc : c ∈ fill S
    · obtain ⟨x, hx, hxS⟩ := ih hc hb
      exact ⟨x, by simp [hx], hxS⟩
    · exact ⟨a, by simp, mem_of_mem_fill_of_notMem_fill ha hc hac⟩

/-- **The local test implies usability**, one direction: under small holes, passing the test `U_R`, `R > 2h`, implies
membership in `𝒞`. -/
theorem mem_usableSet_of_uTest {h R : ℕ} {v : ℤ × ℤ} (hsm : SmallAt Bd h v) (hR : 2 * h < R)
    (hU : UTest Bd R v) : v ∈ usableSet Bd := by
  intro u hu hv
  obtain ⟨w, p, hwR, hp⟩ := hU
  obtain ⟨hf, hc⟩ := hsm u hu hv
  have hw : w ∉ fill (starComp Bd u) := fun hw => by
    obtain ⟨h1, h2⟩ := near_of_mem_fill hf (mem_starComp_self hu) hw
    obtain ⟨h3, h4⟩ := near_of_mem_fill hf (mem_starComp_self hu) hv
    rw [abs_le] at h1 h2 h3 h4
    have e1 : |w.1 - v.1| < R := by rw [abs_lt]; constructor <;> omega
    have e2 : |w.2 - v.2| < R := by rw [abs_lt]; constructor <;> omega
    exact absurd hwR (not_le.2 (max_lt e1 e2))
  obtain ⟨x, hx, hxS⟩ := exists_mem_of_exit p hv hw
  exact (hp x hx).1 (starComp_subset u hxS)

/-- **Usability implies the local test**, other direction: under small holes along the ray to the right, a vertex of
`𝒞` passes the test `U_R`. -/
theorem uTest_of_mem_usableSet {h R : ℕ} {v : ℤ × ℤ} (hR : 1 ≤ R) (hv : v ∈ usableSet Bd)
    (hsm : ∀ t : ℕ, t ≤ R + 2 * h → SmallAt Bd h (v + ((t : ℤ), 0))) : UTest Bd R v := by
  classical
  -- a usable vertex to the right
  have he : squareLattice.Adj 0 ((1, 0) : ℤ × ℤ) := by rw [adj_iff_coord]; simp
  obtain ⟨t, ht, hq⟩ := exists_exit he (hsm R (by omega))
  have hqe : v + ((R : ℤ), 0) + (t : ℤ) • ((1, 0) : ℤ × ℤ) = (v.1 + (R + t : ℕ), v.2) := by
    ext <;> simp; ring
  rw [hqe] at hq
  set γ : squareLattice.Walk v (v.1 + (R + t : ℕ), v.2) :=
    (hWalk v.2 v.1 (v.1 + (R + t : ℕ))).copy rfl rfl with hγ
  have hfin : ∀ x ∈ γ.support, x ∈ Bd → (starComp Bd x).Finite := by
    intro x hx hxB
    rw [hγ, Walk.support_copy] at hx
    obtain ⟨hx2, hx1⟩ := mem_support_hWalk hx
    have hxv : x = v + ((((x.1 - v.1).toNat : ℕ) : ℤ), 0) := by
      ext
      · simp only [Prod.fst_add]; omega
      · simp [hx2]
    have hle : (x.1 - v.1).toNat ≤ R + 2 * h := by omega
    have := hsm _ hle
    rw [← hxv] at this
    exact (this x hxB (subset_fill _ (mem_starComp_self hxB))).1
  obtain ⟨wd, hwd1, -, -⟩ := exists_good_detour γ.length γ le_rfl hv hq hfin
  -- the first vertex at sup distance `R`
  have hex : ∃ k, (R : ℤ) ≤ max |(wd.getVert k).1 - v.1| |(wd.getVert k).2 - v.2| := by
    refine ⟨wd.length, ?_⟩
    rw [Walk.getVert_length]
    refine le_trans ?_ (le_max_left _ _)
    simp only
    rw [abs_of_nonneg (by omega)]
    omega
  set k := Nat.find hex with hk
  have hk0 : k ≠ 0 := by
    intro h0
    have := Nat.find_spec hex
    rw [← hk, h0, Walk.getVert_zero] at this
    simp at this
    omega
  have hbefore : ∀ j < k, |(wd.getVert j).1 - v.1| < R ∧ |(wd.getVert j).2 - v.2| < R := by
    intro j hj
    have := Nat.find_min hex hj
    push Not at this
    exact ⟨lt_of_le_of_lt (le_max_left _ _) this, lt_of_le_of_lt (le_max_right _ _) this⟩
  refine ⟨wd.getVert k, wd.take k, Nat.find_spec hex, fun x hx => ?_⟩
  obtain ⟨j, hj, rfl⟩ := exists_getVert_of_mem_take hx
  refine ⟨hwd1 _ (wd.getVert_mem_support j), ?_⟩
  by_cases hjk : j < k
  · exact ⟨(hbefore j hjk).1.le, (hbefore j hjk).2.le⟩
  · -- one step after a vertex strictly inside the ball
    obtain ⟨b1, b2⟩ := hbefore (j - 1) (by omega)
    have hstep : |(wd.getVert j).1 - (wd.getVert (j - 1)).1| ≤ 1 ∧
        |(wd.getVert j).2 - (wd.getVert (j - 1)).2| ≤ 1 := by
      rcases le_or_gt wd.length (j - 1) with hl | hl
      · rw [Walk.getVert_of_length_le wd hl, Walk.getVert_of_length_le wd (by omega)]
        simp
      · have := adj_iff_coord.1 (wd.adj_getVert_succ hl)
        rw [show j - 1 + 1 = j by omega] at this
        constructor <;> rw [abs_le] <;> omega
    rw [abs_lt] at b1 b2
    rw [abs_le, abs_le] at hstep
    constructor <;> rw [abs_le] <;> constructor <;> omega

end AhlbergHoffman.R413
