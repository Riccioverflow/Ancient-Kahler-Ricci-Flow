import KRFSphere.Exclusion

/-! # Holomorphic curves in a compact part of a convergence chart -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Connection.ParallelTransport
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Geodesic.Equation
open DifferentialGeometry.Geometry.Operator

namespace AncientKRF.Sphere
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M} {u : ℂ → M}

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  {L : Type*} [TopologicalSpace L] {K : ModelWithCorners ℝ A L}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace L Y]
  {V : TangentJ K Y} {φ : Y → M} {v : ℂ → Y}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [IsManifold I ∞ M] in
theorem Holomorphic.push (hv : Holomorphic V v)
    (he : ∀ z, ContMDiffAt K I ∞ φ (v z))
    (hj : ∀ z w, mfderiv K I φ (v z) (V (v z) w) =
      J (φ (v z)) (mfderiv K I φ (v z) w)) : Holomorphic J (φ ∘ v) where
  smooth z := (he z).comp z (hv.smooth z)
  cr z := by
    rw [mfderiv_comp z ((he z).mdifferentiableAt (by decide))
      ((hv.smooth z).mdifferentiableAt (by decide))]
    exact (congrArg (mfderiv K I φ (v z)) (hv.cr z)).trans (hj z _)

/-- No bound on the family of chart maps or their derivatives is required.
The potential is bounded separately on each compact image. -/
theorem constant_in_chart {ρ : M → ℝ} (hk : IsKahler g J) (hr : StrictPSH g J ρ)
    {s : Set Y} (hs : IsCompact s)
    (he : ∀ y ∈ s, ContMDiffAt K I ∞ φ y) (hi : InjOn φ s)
    (hj : ∀ y ∈ s, ∀ w, mfderiv K I φ y (V y w) = J (φ y) (mfderiv K I φ y w))
    (hv : Holomorphic V v) (hvs : ∀ z, v z ∈ s) (x y : ℂ) : v x = v y := by
  have hφ : ContinuousOn φ s := fun y hy => (he y hy).continuousAt.continuousWithinAt
  obtain ⟨B,hB⟩ := ((hs.image_of_continuousOn hφ).image hr.smooth.continuous).bddAbove
  have hb (z : ℂ) : ρ ((φ ∘ v) z) ≤ B := hB ⟨_,⟨_,hvs z,rfl⟩,rfl⟩
  have hu := hv.push (fun z => he _ (hvs z)) (fun z => hj _ (hvs z))
  exact hi (hvs x) (hvs y) (hu.constant hk hr hb x y)

/-- Two distinct values suffice to detect a nonconstant curve under
pointwise convergence. No area or homotopy assumption is needed. -/
theorem eventually_distinct [T2Space Y] {vᵢ : ℕ → ℂ → Y} {x y : ℂ} (hne : v x ≠ v y)
    (hx : Tendsto (fun i => vᵢ i x) atTop (𝓝 (v x)))
    (hy : Tendsto (fun i => vᵢ i y) atTop (𝓝 (v y))) :
    ∀ᶠ i in atTop, vᵢ i x ≠ vᵢ i y :=
  (hx.prodMk_nhds hy).eventually (isClosed_diagonal.isOpen_compl.mem_nhds hne)

end AncientKRF.Sphere
end
