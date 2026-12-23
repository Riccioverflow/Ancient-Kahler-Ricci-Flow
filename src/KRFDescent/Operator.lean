import KRFDescent.Connection

/-! # Projecting parallel endomorphisms through one product factor. -/
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.VectorField

namespace AncientKRF.Descent
open Product
set_option maxHeartbeats 900000
local notation "R" => 𝓘(ℝ,ℝ)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]

/-- After dropping a single real direction, the projected endomorphism
is still parallel. Its square need not be minus the identity. -/
structure ParallelOperator (g : SmoothRiemannianMetric I M) (A : TangentJ I M) : Prop where
  smooth : ∀ V : SmoothField I M, ContMDiff I (I.prod 𝓘(ℝ,E)) ∞
    (T% fun x => A x (V x))
  parallel : ∀ (V : SmoothField I M) (x : M) (u : TangentSpace I x),
    leviCivitaConnection g (fun y => A y (V y)) x u =
      A x (leviCivitaConnection g V x u)

def project (A : TangentJ (I.prod R) (M × ℝ)) : TangentJ I M :=
  fun x => {
    toFun := fun v => (A (x,0) (v,0)).1
    map_add' := by
      intro v w
      have e : ((v+w,0) : TangentSpace (I.prod R) (x,(0:ℝ))) =
          (v,0) + (w,0) := Prod.ext rfl (zero_add (0 : ℝ)).symm
      exact congrArg Prod.fst ((congrArg (A (x,0)) e).trans (map_add _ _ _))
    map_smul' := by
      intro c v
      have e : ((c • v,0) : TangentSpace (I.prod R) (x,(0:ℝ))) =
          c • (v,0) := Prod.ext rfl (smul_zero c).symm
      exact congrArg Prod.fst ((congrArg (A (x,0)) e).trans (map_smul _ _ _))
  }

omit [T2Space M] in
theorem operator {g : SmoothRiemannianMetric I M} {A : TangentJ I M}
    (k : IsKahler g A) : ParallelOperator g A :=
  ⟨fun V => k.smooth _ V.contMDiff,fun V => k.parallel _ V.contMDiff⟩

theorem ParallelOperator.projected {g : SmoothRiemannianMetric I M}
    {A : TangentJ (I.prod R) (M × ℝ)}
    (p : ParallelOperator (g.prod (euclideanMetric (E := ℝ))) A) :
    ParallelOperator g (project A) := by
  let W (V : SmoothField I M) : SmoothField (I.prod R) (M × ℝ) :=
    ⟨fun y => A y (horizontal V y),p.smooth (horizontal V)⟩
  refine ⟨fun V => (slice (W V) 0).contMDiff,?_⟩
  intro V x u
  change leviCivitaConnection g (slice (W V) 0) x u = _
  rw [slice_cov]
  have e := p.parallel (horizontal V) (x,0) (u,0)
  rw [horizontal_cov g V x 0 u] at e
  exact congrArg Prod.fst e

end AncientKRF.Descent
