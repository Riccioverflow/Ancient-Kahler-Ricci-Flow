import FullKRF.RealFrames
import FullKRF.CrossCartan
import FullKRF.LowFactors

/-! # Finitely many isometry classes of normalized real compact symmetric factors in bounded dimension -/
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
universe u v
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false



namespace RealFactor

theorem finite_in_dimension (n : ℕ) :
    ∃ w : Finset (RealFactor.{u} n), ∀ A : RealFactor.{u} n, ∃ D ∈ w, A.Isometric D := by
  classical
  let p (A : RealFactor.{u} n) : A.X := Classical.choice inferInstance
  obtain ⟨w,hw⟩ := frames n p
  refine ⟨w,fun A => ?_⟩
  obtain ⟨D,hd,L,hi,hr⟩ := hw A
  refine ⟨D,hd,?_⟩
  by_cases h : n = 0
  · exact A.isometric_low D (by omega)
  let : NeZero n := ⟨h⟩
  obtain ⟨f,_,_,hf⟩ := Cross.cartan (p := p A) (q := p D)
    A.symm.parallel.radial D.symm.parallel.radial L hi hr
  refine ⟨f.toEquiv,fun x y => ?_⟩
  rw [← hf,riemannianEDistOf_pullbackMetricCross]
  rfl

theorem finite_up_to (n : ℕ) :
    ∃ (I : Type (u+1)) (_ : Finite I) (A : I → Packed.{u}),
      ∀ {k : ℕ} (D : RealFactor.{u} k), k ≤ n → ∃ i, D.Isometric (A i).2 := by
  choose w hw using finite_in_dimension.{u}
  let I := Σ k : Fin (n+1), ↥(w k.val)
  let A : I → Packed.{u} := fun i => ⟨i.1.val,i.2.val⟩
  refine ⟨I,inferInstance,A,?_⟩
  intro k D hk
  obtain ⟨B,hB,h⟩ := hw k D
  exact ⟨⟨⟨k,by omega⟩,⟨B,hB⟩⟩,h⟩

end RealFactor

end Paper
end AncientKRF
end
