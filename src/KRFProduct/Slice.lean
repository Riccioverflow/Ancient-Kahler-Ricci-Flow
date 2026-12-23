import KRFProduct.Line
import KRFProduct.Volume
import DifferentialGeometry.Geometry.Connection.Product

/-! # Restricting vector fields to a fixed horizontal slice. -/
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.VectorField

namespace AncientKRF.Product

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

def slice (Z : SmoothField (I.prod 𝓘(ℝ,ℝ)) (M × ℝ)) (s : ℝ) :
    SmoothField I M := by
  refine ⟨fun x => (Z (x,s)).1, ?_⟩
  have h : ContMDiff I (I.prod 𝓘(ℝ,ℝ)) ∞ (fun x : M => (x,s)) :=
    contMDiff_id.prodMk contMDiff_const
  have e := contMDiff_equivTangentBundleProd (I := I) (I' := 𝓘(ℝ,ℝ)) (M := M)
    (M' := ℝ) (n := ∞)
  exact (e.comp (Z.contMDiff.comp h)).fst

omit [FiniteDimensional ℝ E] in
theorem slice_apply (Z : SmoothField (I.prod 𝓘(ℝ,ℝ)) (M × ℝ)) (s : ℝ) (x : M) :
    slice Z s x = (Z (x,s)).1 := rfl

end AncientKRF.Product
