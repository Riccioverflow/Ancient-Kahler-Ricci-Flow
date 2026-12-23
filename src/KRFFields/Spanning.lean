import KRFFields.Later

/-! # From extension of null vectors at each time to simultaneous parallel fields. -/
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.LieDerivative
open DifferentialGeometry.Analysis.ODE
namespace AncientKRF
set_option maxHeartbeats 850000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
  {S : SolutionFamily (I := I) (M := M)} {J : TangentJ I M} {κ : ℝ}
open DifferentialGeometry.Geometry.Curvature

/-- A single-slice global extension property. -/
def ExtendsNullVectors (g : SmoothRiemannianMetric I M) : Prop :=
  ∀ (x : M) (v : TangentSpace I x), v ∈ (ricciSharp g x).ker →
    ∃ X : SmoothField I M, X x = v ∧ ParallelField g X

structure CommonKernel (S : SolutionFamily (I := I) (M := M)) : Prop where
  fixed : ∀ a b x, (ricciSharp (S.metric a) x).ker = (ricciSharp (S.metric b) x).ker
  rank : ∀ a b x y, ricciRank (S.metric a) x = ricciRank (S.metric b) y
  fields : ∀ a (x : M) (v : TangentSpace I x), v ∈ (ricciSharp (S.metric a) x).ker ↔
    ∃ X : SmoothField I M, X x = v ∧ ∀ b, ParallelField (S.metric b) X

omit [CompleteSpace E] [T2Space M] in
theorem ParallelField.unique [ConnectedSpace M] {g : SmoothRiemannianMetric I M}
    {X Y : SmoothField I M} (hx : ParallelField g X) (hy : ParallelField g Y)
    {x : M} (he : X x = Y x) : X = Y := by
  have p : ParallelOn g univ X := ⟨fun y _ => X.contMDiff y, fun y _ => hx y⟩
  have q : ParallelOn g univ Y := ⟨fun y _ => Y.contMDiff y, fun y _ => hy y⟩
  ext y
  exact p.unique q isOpen_univ isPreconnected_univ (mem_univ x) he y (mem_univ y)

variable [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
  [NeZero (Module.finrank ℝ E)]

theorem EternalKappaSolution.common_of_extension (h : EternalKappaSolution S J κ)
    (exts : ∀ a, ExtendsNullVectors (S.metric a)) : CommonKernel S := by
  obtain ⟨rank_le,_,par⟩ := h.ricci_rank
  have fw {a b : ℝ} (hab : a ≤ b) (x : M) :
      (ricciSharp (S.metric a) x).ker = (ricciSharp (S.metric b) x).ker := by
    apply Submodule.eq_of_le_of_finrank_le
    · intro v hv
      obtain ⟨X,rfl,P⟩ := exts a x v hv
      exact h.null_later hab X P x
    · have ma := (ricciSharp (S.metric a) x).toLinearMap.finrank_range_add_finrank_ker
      have mb := (ricciSharp (S.metric b) x).toLinearMap.finrank_range_add_finrank_ker
      have l := rank_le a b hab x x
      unfold ricciRank at l
      omega
  have eq (a b : ℝ) (x : M) :
      (ricciSharp (S.metric a) x).ker = (ricciSharp (S.metric b) x).ker :=
    (le_total a b).elim (fun k => fw k x) (fun k => (fw k x).symm)
  refine ⟨eq, ?_, ?_⟩
  · intro a b x y
    rw [(par b).rank y x]
    have ma := (ricciSharp (S.metric a) x).toLinearMap.finrank_range_add_finrank_ker
    have mb := (ricciSharp (S.metric b) x).toLinearMap.finrank_range_add_finrank_ker
    have m := congrArg (fun K : Submodule ℝ (TangentSpace I x) => Module.finrank ℝ K) (eq a b x)
    unfold ricciRank
    omega
  · intro a x v
    constructor
    · intro hv
      obtain ⟨X,e,P⟩ := exts a x v hv
      refine ⟨X,e,fun b => ?_⟩
      rcases le_total a b with hab|hba
      · exact h.parallel_later hab X P
      · obtain ⟨Y,d,Q⟩ := exts b x v (by rwa [← eq a b x])
        have same := P.unique (h.parallel_later hba Y Q) (e.trans d.symm)
        exact same.symm ▸ Q
    · rintro ⟨X,rfl,P⟩
      exact h.null_later le_rfl X (P a) x

end AncientKRF
