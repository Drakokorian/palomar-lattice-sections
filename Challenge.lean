module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Finset.Max

@[expose] public section

noncomputable section
namespace Sections
open Set Module

/-- Real four-space, with coordinates grouped into two pairs. -/
abbrev E := (ℝ × ℝ) × (ℝ × ℝ)

/-- An integer coordinate embedded in the reals. -/
def integral (x : ℝ) : Prop := ∃ i : ℤ, (i:ℝ)=x

/-- Membership in the standard four-dimensional integer lattice. -/
def lattice (p : E) : Prop :=
  integral p.1.1 ∧ integral p.1.2 ∧ integral p.2.1 ∧ integral p.2.2

/-- A family of boxes with three variable side lengths at height t between zero and k. -/
def region (k : ℝ) : Set E := {p |
  p.2.2 ∈ Icc 0 k ∧ p.1.1 ∈ Icc 0 (3*k+p.2.2) ∧
  p.1.2 ∈ Icc 0 (4*k+p.2.2) ∧ p.2.1 ∈ Icc 0 (2*k-p.2.2)}

/-- The proposed counterexample at scale one. -/
def body := region 1

/-- Dilation by the natural number k. -/
def dilation (P : Set E) (k : ℕ) : Set E := (fun x => (k:ℝ) • x) '' P

/-- An affine subspace of the ambient real vector space. -/
abbrev Plane := AffineSubspace ℝ E

/-- Dimension of the direction space of an affine subspace. -/
def rank (A : Plane) := finrank ℝ A.direction

/-- Dimension of the affine span of a set. -/
def dimension (S : Set E) := rank (affineSpan ℝ S)

/-- The section cut out by A at scale k. -/
def cut (P : Set E) (k : ℕ) (A : Plane) : Set E := dilation P k ∩ ↑A

/-- Agreement beyond a threshold with a polynomial for each residue class of a positive period. -/
def EventuallyQP (D : ℕ → ℕ) : Prop :=
  ∃ L N : ℕ, 0<L ∧ ∃ f : ℕ → Polynomial ℝ, ∀ k ≥ N, (D k:ℝ) = (f (k%L)).eval (k:ℝ)

/-- Lattice points contained in S. -/
def points (S : Set E) : Set E := {p | p ∈ S ∧ lattice p}

/-- Number of lattice points, using natural cardinality. -/
def pop (S : Set E) := (points S).ncard

/-- A full-dimensional convex hull of finitely many lattice points. -/
def LatticePolytope4 (P : Set E) : Prop :=
  dimension P=4 ∧ ∃ V : Set E, V.Finite ∧ (∀ p ∈ V, lattice p) ∧ P=convexHull ℝ V

/-- A section by an affine three-plane. The flag optionally requires dimension three for the intersection. -/
def Section3 (full : Bool) (P : Set E) (k : ℕ) (S : Set E) : Prop :=
  (∃ A : Plane, rank A=3 ∧ S=cut P k A) ∧ (full=true → dimension S=3)

/-- Distinct sections attaining the largest lattice-point count. -/
def maximizers (full : Bool) (P : Set E) (k : ℕ) : Set (Set E) :=
  {S | Section3 full P k S ∧ ∀ T, Section3 full P k T → pop T ≤ pop S}

/-- Natural cardinality of the set of maximizing sections. -/
def LD (full : Bool) (P : Set E) (k : ℕ) : ℕ := (maximizers full P k).ncard

/-- The explicit polytope violates eventual quasi-polynomiality under both conventions. -/
theorem counterexample : LatticePolytope4 body ∧
    ∀ full : Bool, ¬EventuallyQP (LD full body) := by sorry

/-- Failure of Conjecture 4.8 already for full three-dimensional sections in real four-space. -/
theorem conjecture_4_8_false :
    ¬∀ P : Set E, LatticePolytope4 P → EventuallyQP (LD true P) := by sorry
end Sections
