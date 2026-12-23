import KRFFlat.Energy

/-! # Local form of the angular energy identity. -/
noncomputable section
open Bundle Manifold Set Function Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Comparison.NormalCoordinates
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Radial
namespace AncientKRF.Flat
set_option maxHeartbeats 800000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
variable [FiniteDimensional ℝ E] [T2Space M] {x : M}
  {g : SmoothRiemannianMetric I M}
variable [BoundarylessManifold I M]

omit [I.Boundaryless] in
theorem energy_radial (X : SmoothField I M)
    (R Y : ∀ z : M, TangentSpace I z)
    (sr : ∀ᶠ z in 𝓝 x, ContMDiffAt I I.tangent ∞ (T% R) z)
    (sy : ∀ᶠ z in 𝓝 x, ContMDiffAt I I.tangent ∞ (T% Y) z)
    (hv : ∀ᶠ z in 𝓝 x, leviCivitaConnection g X z (R z) = 0)
    (hb : VectorField.mlieBracket I R Y x = -Y x)
    (hc : riemannOp (leviCivitaConnection g) x (R x) (Y x) (X x) = 0) :
    ContMDiffAt I 𝓘(ℝ,ℝ) ∞ (energy g X Y) x ∧
    mfderiv I 𝓘(ℝ, ℝ) (energy g X Y) x (R x) = (-2 : ℝ) * energy g X Y x := by
  obtain ⟨S,hS⟩ := localize sr
  obtain ⟨T,hT⟩ := localize sy
  have e : energy g X T =ᶠ[𝓝 x] energy g X Y := by
    filter_upwards [hT] with z hz
    simp only [energy, hz]
  refine ⟨((smooth_energy g X T) x).congr_of_eventuallyEq e.symm, ?_⟩
  have rx : S x = R x := hS.self_of_nhds
  have yx : T x = Y x := hT.self_of_nhds
  have ht : VectorField.mlieBracket I S T x = -T x := by
    have r : (S : ∀ z : M, TangentSpace I z) =ᶠ[𝓝 x] R := hS
    have t : (T : ∀ z : M, TangentSpace I z) =ᶠ[𝓝 x] Y := hT
    rw [r.mlieBracket_vectorField_eq t, hb, yx]
  have hz : ∀ᶠ z in 𝓝 x, leviCivitaConnection g X z (S z) = 0 := by
    filter_upwards [hS,hv] with z a b
    rwa [a]
  have hh := energy_radial_global X S T hz ht (by rw [rx, yx, hc])
  rw [rx] at hh
  have ee := DFunLike.congr_fun (e.symm.mfderiv_eq (I := I) (I' := 𝓘(ℝ,ℝ))) (R x)
  exact ee.trans (hh.trans (congrArg (fun a : ℝ => (-2 : ℝ) * a) e.eq_of_nhds))

end AncientKRF.Flat
