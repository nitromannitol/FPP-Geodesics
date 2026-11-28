/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Deterministic.Replacement.Clusters
import Mathlib.Tactic.Linarith

/-! # Translation covariance of the finite cluster rule

Integer translation of the flag/test predicates translates the complete-cluster test, its
accepted intervals, the root to which each covered slot sends its charge, and the covered
mask. These are the deterministic identities behind stationarity of the replacement rule
under the lattice period `A` (a world-space consumer composes them with the shift action
of its world).
-/

@[expose] public noncomputable section

open Set

namespace AhlbergHoffman.Strict.R415.Deterministic.Replacement

theorem shortCluster_add {F : ℤ → Prop} {G L a b k : ℤ}
    (h : ShortCluster (fun j => F (j + k)) G L a b) :
    ShortCluster F G L (a + k) (b + k) := by
  obtain ⟨hab, hlen, hFa, hFb, hleft, hright, hconn⟩ := h
  refine ⟨by omega, by omega, hFa, hFb, ?_, ?_, ?_⟩
  · intro j hj
    have hh := hleft (j - k) ⟨by have := hj.1; omega, by have := hj.2; omega⟩
    simpa only [sub_add_cancel] using hh
  · intro j hj
    have hh := hright (j - k) ⟨by have := hj.1; omega, by have := hj.2; omega⟩
    simpa only [sub_add_cancel] using hh
  · intro t ht
    obtain ⟨j, hj, l, hl, hFj, hFl, hjl⟩ :=
      hconn (t - k) ⟨by have := ht.1; omega, by have := ht.2; omega⟩
    have hja := hj.1
    have hjt := hj.2
    have hlt := hl.1
    have hlb := hl.2
    exact ⟨j + k, ⟨by omega, by omega⟩, l + k, ⟨by omega, by omega⟩, hFj, hFl, by omega⟩

theorem shortCluster_translate (F : ℤ → Prop) (G L a b k : ℤ) :
    ShortCluster (fun j => F (j + k)) G L a b ↔ ShortCluster F G L (a + k) (b + k) := by
  refine ⟨shortCluster_add, ?_⟩
  intro h
  have h' : ShortCluster (fun j => F ((j + -k) + k)) G L (a + k) (b + k) := by
    simpa only [add_assoc, neg_add_cancel, add_zero] using h
  simpa only [add_assoc, add_neg_cancel, add_zero] using
    shortCluster_add (F := fun j => F (j + k)) (k := -k) h'

theorem acceptedCluster_add {F Um Up : ℤ → Prop} {G L B a b k : ℤ}
    (h : AcceptedCluster (fun j => F (j + k)) (fun j => Um (j + k)) (fun j => Up (j + k))
      G L B a b) :
    AcceptedCluster F Um Up G L B (a + k) (b + k) := by
  refine ⟨shortCluster_add h.1, ?_, ?_⟩
  · simpa only [show a - B + k = a + k - B by omega] using h.2.1
  · simpa only [show b + B + k = b + k + B by omega] using h.2.2

theorem acceptedCluster_translate (F Um Up : ℤ → Prop) (G L B a b k : ℤ) :
    AcceptedCluster (fun j => F (j + k)) (fun j => Um (j + k)) (fun j => Up (j + k))
      G L B a b ↔ AcceptedCluster F Um Up G L B (a + k) (b + k) := by
  refine ⟨acceptedCluster_add, fun h => ?_⟩
  refine ⟨(shortCluster_translate F G L a b k).mpr h.1, ?_, ?_⟩
  · simpa only [show a + k - B = a - B + k by omega] using h.2.1
  · simpa only [show b + k + B = b + B + k by omega] using h.2.2

theorem coversFrom_add {F Um Up : ℤ → Prop} {G L B a i k : ℤ}
    (h : CoversFrom (fun j => F (j + k)) (fun j => Um (j + k)) (fun j => Up (j + k))
      G L B a i) :
    CoversFrom F Um Up G L B (a + k) (i + k) := by
  obtain ⟨b, hb, ⟨hc, hm, hp⟩, hi⟩ := h
  have hba := hb.1
  have hbl := hb.2
  have hi' : a - B ≤ i ∧ i ≤ b + B := hi
  refine ⟨b + k, ⟨by omega, by omega⟩, ⟨shortCluster_add hc, ?_, ?_⟩, ⟨by omega, by omega⟩⟩
  · simpa only [show a - B + k = a + k - B by omega] using hm
  · simpa only [show b + B + k = b + k + B by omega] using hp

theorem coversFrom_translate (F Um Up : ℤ → Prop) (G L B a i k : ℤ) :
    CoversFrom (fun j => F (j + k)) (fun j => Um (j + k)) (fun j => Up (j + k)) G L B a i ↔
      CoversFrom F Um Up G L B (a + k) (i + k) := by
  refine ⟨coversFrom_add, ?_⟩
  intro h
  have h' : CoversFrom (fun j => F ((j + -k) + k)) (fun j => Um ((j + -k) + k))
      (fun j => Up ((j + -k) + k)) G L B (a + k) (i + k) := by
    simpa only [add_assoc, neg_add_cancel, add_zero] using h
  simpa only [add_assoc, add_neg_cancel, add_zero] using
    coversFrom_add (F := fun j => F (j + k)) (Um := fun j => Um (j + k))
      (Up := fun j => Up (j + k)) (k := -k) h'

/-- The covered mask commutes with integer translation of all flags and tests. -/
theorem covered_translate (F Um Up : ℤ → Prop) (G L B i k : ℤ) :
    Covered (fun j => F (j + k)) (fun j => Um (j + k)) (fun j => Up (j + k)) G L B i ↔
      Covered F Um Up G L B (i + k) := by
  rw [covered_iff_exists_coversFrom, covered_iff_exists_coversFrom]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a + k, coversFrom_add ha⟩
  · rintro ⟨a, ha⟩
    refine ⟨a - k, (coversFrom_translate F Um Up G L B (a - k) i k).mpr ?_⟩
    simpa only [sub_add_cancel] using ha

end AhlbergHoffman.Strict.R415.Deterministic.Replacement
