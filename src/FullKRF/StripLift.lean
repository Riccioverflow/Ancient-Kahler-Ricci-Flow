import FullKRF.StripDistance
import FullKRF.ComparisonLiftMetric
import DifferentialGeometry.Topology.Manifold.ContMDiff.OpenSubtype

/-! # Construction of a pointed comparison lift on a large product strip -/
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

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
    {κ : ℝ}
variable {N : Type v} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    [IsManifold (𝓡 n) ∞ N] [T2Space N] {H : SmoothRiemannianMetric (𝓡 n) N}
    {P : RealPresentation G} {Q : RealPresentation H}
    {x : M} {y : N} {p : P.V} {q : Q.V} {ε r s : ℝ}
    {C : PointedComparison G x H y ε}

variable {a : P.N.total P.m} {b : Q.N.total Q.m} {R W L : ℝ}

structure StripLift (C : PointedComparison G x H y ε)
    (P : RealPresentation G) (Q : RealPresentation H)
    (a : P.N.total P.m) (b : Q.N.total Q.m) (R W L : ℝ) where
  F : P.N.total P.m → Q.N.total Q.m
  center : F a = b
  continuous : Continuous (F ∘ (Subtype.val : P.strip a (6*(W+R)) → _))
  compatible : ∀ z, dist z.2 a.2 < 6*(W+R) → ∃ hz : P.projection z ∈ C.U,
    Q.projection (F z) = (C.φ ⟨P.projection z,hz⟩).val
  bound : ∀ z w, dist z.2 a.2 < R → dist w.2 a.2 < R →
    Q.N.D (F z) (F w) ≤ L * P.N.D z w

namespace StripLift

theorem exists_lift (ha : P.projection a = x) (hb : Q.projection b = y)
    (hw : ∀ z w, P.N.d z w ≤ W) (hp : 0 ≤ W) (hr : 0 < R)
    (hε : W+6*(W+R) ≤ ε⁻¹-ε)
    (hl : 0 ≤ L) (hs : C.Stretch L) : Nonempty (StripLift C P Q a b R W L) := by
  classical
  let S := 6*(W+R)
  have hS : 0 < S := by unfold S; positivity
  have hrS : R ≤ S := by unfold S; linarith
  let U := P.strip a S
  let : SimplyConnectedSpace U := P.box_simply a.2 hS
  let : LocallyPathConnectedSpace U := P.box_local a.2 S
  have hi : riemannianBallOf G (P.projection a) (ε⁻¹-ε) ⊆ (C.U : Set M) := by
    rw [ha]
    exact C.source_inner
  let u : U → C.U := fun z => ⟨P.projection z.val,P.strip_source a hi hw hε z⟩
  have hu : ContMDiff ((𝓡 P.k).prod (𝓡 P.m)) (𝓡 n) ∞ u := by
    apply (DifferentialGeometry.Manifold.contMDiff_subtypeVal_comp_iff C.U u).mp
    exact P.localD.contMDiff.comp (contMDiff_subtype_val (U := U))
  let v : ContinuousMap U N :=
    ⟨Subtype.val ∘ C.φ ∘ u,continuous_subtype_val.comp (C.φ.continuous.comp hu.continuous)⟩
  let a₀ : U := ⟨a,show dist a.2 a.2 < S by simpa using hS⟩
  have hc : Q.projection b = v a₀ := by
    have he : u a₀ = ⟨x,C.source_point⟩ := Subtype.ext ha
    change Q.projection b = (C.φ (u a₀)).val
    rw [he,C.pointed,hb]
  obtain ⟨f,⟨hf,hq⟩,_⟩ := Q.cover.existsUnique_continuousMap_lifts v a₀ b hc
  let F : P.N.total P.m → Q.N.total Q.m := fun z => if hz : z ∈ U then f ⟨z,hz⟩ else b
  have he (z : U) : F z.val = f z := dite_eq_left z.property
  refine ⟨⟨F,(he a₀).trans hf,?_,?_,?_⟩⟩
  · have eq : F ∘ (Subtype.val : U → _) = f := funext he
    exact eq.symm ▸ f.continuous
  · intro z hz
    let z' : U := ⟨z,hz⟩
    refine ⟨(u z').property,?_⟩
    rw [show F z = f z' from he z']
    exact congrFun hq z'
  intro z w hz hw'
  let z' : U := ⟨z,hz.trans_le hrS⟩
  let w' : U := ⟨w,hw'.trans_le hrS⟩
  have h := RealPresentation.lift_distance (P := P) (Q := Q) (C := C)
    hu rfl f hq hl hs z' w'
  rw [P.strip_distance a hw hp hr z' w' hz hw',← Q.strip_finite,← P.strip_finite,
    ← ENNReal.ofReal_mul hl] at h
  rw [show F z = f z' from he z',show F w = f w' from he w']
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hl (P.N.D_nonneg _ _))).mp h

end StripLift

end Paper
end AncientKRF
end
