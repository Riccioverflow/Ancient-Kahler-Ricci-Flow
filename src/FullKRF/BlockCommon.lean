import FullKRF.BlockNoncollapse
import FullKRF.BlockList

/-! # A common noncollapse constant for the whole family of constituent factors -/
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

open Factor
namespace CompactBlock

theorem decrease (A : CompactBlock.{u}) (h : A.F.Noncollapsed κ)
    (hp : 0 < b) (hle : b ≤ κ) : A.F.Noncollapsed b := by
  intro t ht
  refine ⟨hp,fun p r hr hs => ?_⟩
  exact le_trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hle) _) ((h _ ht).2 p r hr hs)

theorem positive_lower {ι : Type*} [Finite ι] (f : ι → ℝ) (hf : ∀ i, 0 < f i) (hκ : 0 < κ) :
    ∃ b : ℝ, 0 < b ∧ b ≤ κ ∧ ∀ i, b ≤ f i := by
  have ht : ∀ᶠ b in 𝓝[>] (0:ℝ), ∀ i, b ≤ f i :=
    eventually_all.mpr fun i => (show ∀ᶠ b in 𝓝 (0:ℝ), b ≤ f i from ge_mem_nhds (hf i)).filter_mono nhdsWithin_le_nhds
  exact ((show ∀ᶠ b in 𝓝[>] (0:ℝ), 0 < b from self_mem_nhdsWithin).and
    (((show ∀ᶠ b in 𝓝 (0:ℝ), b ≤ κ from ge_mem_nhds hκ).filter_mono
      nhdsWithin_le_nhds).and ht)).exists

theorem common (D : ℕ) (hκ : 0 < κ) :
    ∃ b : ℝ, 0 < b ∧ ∀ C : CompactBlock.{u}, C.d = D → C.F.Noncollapsed κ →
      ∀ S : Decomposition C, ∀ i, (S.factor i).F.Noncollapsed b := by
  induction D using Nat.strong_induction_on generalizing κ with
  | ind D ih =>
    choose f hf hf' using fun i : Fin D =>
      ih i.val i.isLt (child_pos D i.val hκ)
    obtain ⟨b,hb,hb',hf''⟩ := positive_lower f hf hκ
    refine ⟨b,hb,?_⟩
    intro C hd h S i
    cases S with
    | atom _ _ => exact C.decrease h hb hb'
    | @split C A B s l r =>
      have ha := NeZero.ne A.d
      have hb₁ := NeZero.ne B.d
      have hdim := s.dim
      have aux (P Q : CompactBlock.{u}) (w : Split C P Q) (hp : P.d < D)
          (e : Decomposition P) (i : Fin e.count) : (e.factor i).F.Noncollapsed b := by
        have hc := w.nc h
        rw [hd] at hc
        let j : Fin D := ⟨P.d,hp⟩
        exact (e.factor i).decrease (hf' j P rfl hc e i) hb (hf'' j)
      refine Fin.addCases (m := l.count) (n := r.count) ?_ ?_ i
      · intro j
        change (Fin.append l.factor r.factor (Fin.castAdd r.count j)).F.Noncollapsed b
        rw [Fin.append_left]
        exact aux A B s (by omega) l j
      · intro j
        change (Fin.append l.factor r.factor (Fin.natAdd l.count j)).F.Noncollapsed b
        rw [Fin.append_right]
        exact aux B A s.swap (by omega) r j

end CompactBlock

end Paper
end AncientKRF
end
