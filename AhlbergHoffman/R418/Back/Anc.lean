/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Data.Int.Interval
public import Mathlib.Topology.Order

/-!
# The finite-ancestry lemma, deterministic part

For a successor map `f : ℤ × ℤ → ℤ × ℤ` we study the ancestor sets
`anc f v = {z | ∃ n, f^[n] z = v}` and the set `infAnc f` of vertices with infinitely many
ancestors. All statements are pathwise (no probability). The main outputs are:

* `exists_pred_mem_infAnc`: a vertex of `infAnc f` with finitely many predecessors has a
  predecessor in `infAnc f`;
* `mem_infAnc_shift`, `mem_lastVisit_shift`: covariance of these notions under the shift
  `g x = f (x + z) - z`;
* `lastVisit_subsingleton`: if `f` is injective on `infAnc f` and forward paths coalesce,
  there is at most one vertex of `infAnc f` on the line `{s = N}` that is the last visit of its
  forward path to the line;
* `lastVisit_nonempty`: if the first coordinate tends to `+∞` along forward paths, a vertex of
  `infAnc f` on the line gives such a last visit.
-/

@[expose] public section

open Filter Function

namespace AhlbergHoffman.R418.Back

/-- The ancestors of `v` for the successor map `f`: vertices whose forward path visits `v`
(including `v` itself). -/
def anc (f : ℤ × ℤ → ℤ × ℤ) (v : ℤ × ℤ) : Set (ℤ × ℤ) := {z | ∃ n, f^[n] z = v}

/-- Vertices with infinitely many ancestors. -/
def infAnc (f : ℤ × ℤ → ℤ × ℤ) : Set (ℤ × ℤ) := {v | (anc f v).Infinite}

/-- Vertices of `infAnc f` on the line `{s = N}` (first coordinate `N`) that are the last visit of
their forward path to that line. -/
def lastVisit (f : ℤ × ℤ → ℤ × ℤ) (N : ℤ) : Set (ℤ × ℤ) :=
  {v | v.1 = N ∧ v ∈ infAnc f ∧ ∀ k, 1 ≤ k → (f^[k] v).1 ≠ N}

variable {f g : ℤ × ℤ → ℤ × ℤ}

theorem mem_anc_iff {v z : ℤ × ℤ} :
    z ∈ anc f v ↔ z = v ∨ ∃ u, f u = v ∧ z ∈ anc f u := by
  constructor
  · rintro ⟨n, hn⟩
    cases n with
    | zero => exact Or.inl hn
    | succ n =>
      exact Or.inr ⟨f^[n] z, by rwa [← Function.iterate_succ_apply' f n z], n, rfl⟩
  · rintro (rfl | ⟨u, rfl, n, hn⟩)
    · exact ⟨0, rfl⟩
    · exact ⟨n + 1, by rw [Function.iterate_succ_apply', hn]⟩

theorem anc_subset_anc_succ (v : ℤ × ℤ) : anc f v ⊆ anc f (f v) := by
  rintro z ⟨n, hn⟩
  exact ⟨n + 1, by rw [Function.iterate_succ_apply', hn]⟩

theorem succ_mem_infAnc {v : ℤ × ℤ} (hv : v ∈ infAnc f) : f v ∈ infAnc f :=
  hv.mono (anc_subset_anc_succ v)

theorem iterate_mem_infAnc {v : ℤ × ℤ} (hv : v ∈ infAnc f) (n : ℕ) : f^[n] v ∈ infAnc f := by
  induction n with
  | zero => exact hv
  | succ n ih => rw [Function.iterate_succ_apply']; exact succ_mem_infAnc ih

/-- A vertex with infinitely many ancestors and finitely many predecessors has a predecessor with
infinitely many ancestors. -/
theorem exists_pred_mem_infAnc {v : ℤ × ℤ} (hfin : {u | f u = v}.Finite) (hv : v ∈ infAnc f) :
    ∃ u, f u = v ∧ u ∈ infAnc f := by
  by_contra h
  push Not at h
  apply hv
  have hsub : anc f v ⊆ {v} ∪ ⋃ u ∈ {u | f u = v}, anc f u := by
    intro z hz
    rcases mem_anc_iff.1 hz with rfl | ⟨u, hu, hzu⟩
    · exact Or.inl rfl
    · exact Or.inr (Set.mem_biUnion hu hzu)
  refine Set.Finite.subset ((Set.finite_singleton v).union (hfin.biUnion fun u hu => ?_)) hsub
  have := h u hu
  simpa [infAnc] using this

theorem iterate_shift {z : ℤ × ℤ} (h : ∀ x, g x = f (x + z) - z) (n : ℕ) (x : ℤ × ℤ) :
    g^[n] x = f^[n] (x + z) - z := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, h, sub_add_cancel, Function.iterate_succ_apply']

theorem mem_anc_shift {z : ℤ × ℤ} (h : ∀ x, g x = f (x + z) - z) (v w : ℤ × ℤ) :
    w ∈ anc g v ↔ w + z ∈ anc f (v + z) := by
  simp only [anc, Set.mem_ofPred_eq, iterate_shift h, sub_eq_iff_eq_add]

theorem mem_infAnc_shift {z : ℤ × ℤ} (h : ∀ x, g x = f (x + z) - z) (v : ℤ × ℤ) :
    v ∈ infAnc g ↔ v + z ∈ infAnc f := by
  have himg : anc f (v + z) = (fun w => w + z) '' anc g v := by
    ext x
    constructor
    · intro hx
      refine ⟨x - z, ?_, sub_add_cancel x z⟩
      rw [mem_anc_shift h]
      simpa using hx
    · rintro ⟨w, hw, rfl⟩
      exact (mem_anc_shift h v w).1 hw
  show (anc g v).Infinite ↔ (anc f (v + z)).Infinite
  rw [himg, Set.infinite_image_iff (add_left_injective z).injOn]

theorem mem_lastVisit_shift {z : ℤ × ℤ} (hz : z.1 = 0) (h : ∀ x, g x = f (x + z) - z) (N : ℤ)
    (v : ℤ × ℤ) : v ∈ lastVisit g N ↔ v + z ∈ lastVisit f N := by
  simp only [lastVisit, Set.mem_ofPred_eq, mem_infAnc_shift h, iterate_shift h, Prod.fst_add,
    Prod.fst_sub, hz, add_zero, sub_zero]

/-- If `f` is injective on `infAnc f`, two vertices of `infAnc f` whose forward paths meet are
related by iterating `f`. -/
theorem meet_chain
    (hinj : ∀ u u', u ∈ infAnc f → u' ∈ infAnc f → f u = f u' → u = u') :
    ∀ (a b : ℕ) (u w : ℤ × ℤ), u ∈ infAnc f → w ∈ infAnc f → f^[a] u = f^[b] w →
      (∃ k, f^[k] w = u) ∨ (∃ k, f^[k] u = w) := by
  intro a
  induction a with
  | zero => intro b u w _ _ h; exact Or.inl ⟨b, h.symm⟩
  | succ a ih =>
    intro b u w hu hw h
    cases b with
    | zero => exact Or.inr ⟨a + 1, h⟩
    | succ b =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at h
      exact ih b u w hu hw
        (hinj _ _ (iterate_mem_infAnc hu a) (iterate_mem_infAnc hw b) h)

theorem lastVisit_subsingleton
    (hinj : ∀ u u', u ∈ infAnc f → u' ∈ infAnc f → f u = f u' → u = u')
    (hcoal : ∀ x y, ∃ a b : ℕ, f^[a] x = f^[b] y) (N : ℤ) : (lastVisit f N).Subsingleton := by
  intro v hv w hw
  obtain ⟨a, b, hab⟩ := hcoal v w
  rcases meet_chain hinj a b v w hv.2.1 hw.2.1 hab with ⟨k, hk⟩ | ⟨k, hk⟩
  · rcases Nat.eq_zero_or_pos k with rfl | hk0
    · exact (by simpa using hk : w = v).symm
    · exact absurd (by rw [hk, hv.1]) (hw.2.2 k hk0)
  · rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simpa using hk
    · exact absurd (by rw [hk, hw.1]) (hv.2.2 k hk0)

theorem lastVisit_nonempty (hs : ∀ x, Tendsto (fun n => (f^[n] x).1) atTop atTop)
    {v : ℤ × ℤ} (hv : v ∈ infAnc f) : (lastVisit f v.1).Nonempty := by
  obtain ⟨n0, hn0⟩ := eventually_atTop.1 ((tendsto_atTop.1 (hs v)) (v.1 + 1))
  classical
  set K := Nat.findGreatest (fun n => (f^[n] v).1 = v.1) n0 with hK
  have hKs : (f^[K] v).1 = v.1 := Nat.findGreatest_spec (P := fun n => (f^[n] v).1 = v.1)
    (Nat.zero_le n0) (by simp)
  refine ⟨f^[K] v, hKs, iterate_mem_infAnc hv K, fun k hk heq => ?_⟩
  rw [← Function.iterate_add_apply] at heq
  by_cases hle : k + K ≤ n0
  · exact Nat.findGreatest_is_greatest (P := fun n => (f^[n] v).1 = v.1) (by omega) hle
      (by simp [heq])
  · have := hn0 (k + K) (by omega)
    omega

end AhlbergHoffman.R418.Back
