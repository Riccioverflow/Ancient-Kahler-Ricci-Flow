import FullKRF.BlockSplitting

/-! # Scalar curvature and dimension of the irreducible factors, with multiplicity -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.Convergence.Naturality

namespace AncientKRF
namespace Paper
universe u
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
    {κ : ℝ}
variable [SigmaCompactSpace M] {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M}

variable {t s b : ℝ}

namespace CompactBlock.Decomposition
variable {C : CompactBlock.{u}}

def count : {C : CompactBlock.{u}} → Decomposition C → ℕ
  | _, .atom _ _ => 1
  | _, .split _ l r => count l + count r

def factor : {C : CompactBlock.{u}} → (S : Decomposition C) → Fin S.count → CompactBlock.{u}
  | _, .atom A _ => fun _ => A
  | _, .split _ l r => Fin.append (factor l) (factor r)

theorem positive (S : Decomposition C) : 0 < S.count := by
  induction S with
  | atom _ _ => exact Nat.zero_lt_one
  | split _ l r hl hr => exact Nat.add_pos_left hl _

theorem each (S : Decomposition C) (i : Fin S.count) :
    NoCompactSplit (S.factor i).g := by
  induction S with
  | atom A h => exact h
  | split s l r hl hr =>
    refine Fin.addCases (m := l.count) (n := r.count) ?_ ?_ i
    · intro j
      change NoCompactSplit (Fin.append l.factor r.factor (Fin.castAdd r.count j)).g
      rw [Fin.append_left]
      exact hl j
    · intro j
      change NoCompactSplit (Fin.append l.factor r.factor (Fin.natAdd l.count j)).g
      rw [Fin.append_right]
      exact hr j

theorem sum {V : Type*} [AddCommMonoid V] (S : Decomposition C)
    (f : CompactBlock.{u} → V) (h : ∀ {C A B : CompactBlock.{u}}, Split C A B → f C = f A + f B) :
    ∑ i, f (S.factor i) = f C := by
  induction S with
  | atom A _ => exact Fin.sum_univ_one _
  | @split C A B s l r hl hr =>
    change ∑ i : Fin (l.count + r.count), f (Fin.append l.factor r.factor i) = _
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left,Fin.append_right,hl,hr]
    exact (h s).symm

theorem scalar_sum (S : Decomposition C) : ∑ i, (S.factor i).scalar = C.scalar :=
  S.sum CompactBlock.scalar (fun s => s.scalar)

theorem dim_sum (S : Decomposition C) : ∑ i, (S.factor i).d = C.d :=
  S.sum CompactBlock.d (fun s => s.dim.symm)

theorem dim_le (S : Decomposition C) (i : Fin S.count) : (S.factor i).d ≤ C.d :=
  (Finset.single_le_sum (f := fun i => (S.factor i).d) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i)).trans_eq S.dim_sum

theorem twice_count (S : Decomposition C) : 2*S.count ≤ C.d := by
  calc
    2*S.count = ∑ _i : Fin S.count, 2 := by simp [Nat.mul_comm]
    _ ≤ ∑ i, (S.factor i).d := by
      apply Finset.sum_le_sum
      intro i _
      obtain ⟨d,hd⟩ := (S.factor i).even
      have := NeZero.ne (S.factor i).d
      omega
    _ = C.d := S.dim_sum

end CompactBlock.Decomposition

end Paper
end AncientKRF
end
