import KRFSphere.Remove

/-! # Dimension descent by actual holomorphic slices on the simply connected shrinker -/
noncomputable section
open Bundle Manifold Filter Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Topology.Morse

namespace AncientKRF.Sphere
set_option maxHeartbeats 1750000
set_option backward.isDefEq.respectTransparency false
universe u
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {M : Type u} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]
  {g : SmoothRiemannianMetric 𝓘(ℝ,E) M} {J : TangentJ 𝓘(ℝ,E) M}

open Product
attribute [local instance] PlaneSplit.topology PlaneSplit.charted PlaneSplit.smooth
  PlaneSplit.t2 PlaneSplit.sigma PlaneSplit.simply

structure PositiveFactor (d : ℕ) where
  N : Type u
  [topology : TopologicalSpace N]
  [charted : ChartedSpace (MorseModel d) N]
  [smooth : IsManifold 𝓘(ℝ,MorseModel d) ∞ N]
  [t2 : T2Space N]
  [sigma : SigmaCompactSpace N]
  [simply : SimplyConnectedSpace N]
  [compact : CompactSpace N]
  metric : SmoothRiemannianMetric 𝓘(ℝ,MorseModel d) N
  complex : TangentJ 𝓘(ℝ,MorseModel d) N
  data : Curved metric complex
  positive : ∀ (x : N) (v : TangentSpace 𝓘(ℝ,MorseModel d) x),
    v ≠ 0 → 0 < ricciTensor metric x v v

attribute [local instance] PositiveFactor.topology PositiveFactor.charted PositiveFactor.smooth
  PositiveFactor.t2 PositiveFactor.sigma PositiveFactor.simply PositiveFactor.compact

theorem PositiveFactor.dimension {d : ℕ} (C : PositiveFactor.{u} d) :
    2 ≤ d ∧ Even d := by
  have hd := C.data.two
  obtain ⟨x,_⟩ := C.data.curved
  let A : MorseModel d →ₗ[ℝ] MorseModel d := C.complex x
  have he := even_of_complex A (C.data.kahler.square x)
  simpa only [MorseModel,Module.finrank_pi,Fintype.card_fin] using And.intro hd he

/-- Record the dimension lost, injectivity of the inclusion and both tangent identities. -/
theorem positive_factor (m : ℕ) {X : Type u} [TopologicalSpace X]
    [ChartedSpace (MorseModel m) X] [IsManifold 𝓘(ℝ,MorseModel m) ∞ X]
    [T2Space X] [SigmaCompactSpace X] [SimplyConnectedSpace X]
    {h : SmoothRiemannianMetric 𝓘(ℝ,MorseModel m) X}
    {K : TangentJ 𝓘(ℝ,MorseModel m) X} (hs : Curved h K) :
    ∃ (d k : ℕ) (C : PositiveFactor.{u} d) (i : C.N → X), m = d + 2*k ∧
      Function.Injective i ∧ HolomorphicImmersion C.metric C.complex h K i := by
  induction m using Nat.strong_induction_on generalizing X with
  | ind m ih =>
    rcases hs.alternative with ⟨hc,hp⟩ | ⟨l,hl,⟨S⟩⟩
    · let : CompactSpace X := hc
      let C : PositiveFactor.{u} m := ⟨X,h,K,hs,hp⟩
      exact ⟨m,0,C,id,by omega,Function.injective_id,HolomorphicImmersion.refl⟩
    · have he : m = l + 2 := by simpa [MorseModel] using hl
      obtain ⟨d,k,C,i,hd,hi,hm⟩ := ih l (by omega) (hs.remove S)
      have hι : Function.Injective (planeSlice S) := by
        intro x y hxy
        exact congrArg (fun p : (S.N × ℝ) × ℝ => p.1.1) (S.F.injective hxy)
      exact ⟨d,k+1,C,planeSlice S ∘ i,by omega,hι.comp hi,(plane_inclusion S hs.kahler).comp hm⟩

end AncientKRF.Sphere
end
