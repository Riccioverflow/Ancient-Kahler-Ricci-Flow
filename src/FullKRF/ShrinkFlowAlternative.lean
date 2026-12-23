import FullKRF.ShrinkTypeI
import FullKRF.RealCompactSplit
import FullKRF.RealFlowPositive
import FullKRF.ShrinkAlternative
import FullKRF.Paper211

/-! # Reduction of the shrinker case to the same compact ancient flow obstruction -/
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
open Symmetry

/-- A compact obstruction in Lemma 2.3 is an obstruction to the ancient
flow classification in the very same dimension. The original soliton
metric occurs in the interior of the time interval. -/
theorem CompactShrink.Obstruction.ancient {C : CompactShrink.{u} n}
    (h : C.Obstruction) :
    ∃ P : RealLeaf.{u} n, P.Obstruction := by
  have hd := h.high
  let : NeZero n := ⟨by omega⟩
  let : IsManifold (𝓡 n) 1 C.X := IsManifold.of_le (I := 𝓡 n) (n := ∞) (by decide)
  let : TopologicalSpace.MetrizableSpace C.X := Manifold.metrizableSpace (𝓡 n) C.X
  let : T3Space C.X := inferInstance
  let : T2Space (TangentBundle (𝓡 n) C.X) := inferInstance
  obtain ⟨c,hc⟩ := C.nc
  have hp := C.soliton.ancient_pic C.pic
  have hi := C.soliton.ancient_typeI C.pic
  have hn := C.soliton.ancient_nc hc
  let P : RealLeaf.{u} n := ⟨C.X,C.soliton.ancient,hp,hi⟩
  have ht : -(1/2:ℝ) ≤ 0 := by norm_num
  refine ⟨P,hd,inferInstanceAs (CompactSpace C.X),⟨c,hn⟩,?_,?_⟩
  · change ¬ Nonempty (FlowSplit C.soliton.ancient)
    rintro ⟨S⟩
    have he := S.splits ht
    rw [C.soliton.ancient_slice] at he
    exact he h.unsplit
  intro hz
  have he := (realKappa_of_typeI hp hi hn).parallel_past hz ht
  rw [C.soliton.ancient_slice] at he
  exact h.varies he

theorem lemma_2_3_flow_alternative [ConnectedSpace M] {f : C^∞⟮𝓡 n,M;ℝ⟯}
    (h : RicciShrinker G f) (hp : ∀ x, PIC2 (paperRm G x)) :
    (∃ Q : RealPresentation G, Centered Q f) ∨
      ∃ d ≤ n, (¬ CompactSpace M → d < n) ∧ ∃ P : RealLeaf.{u} d, P.Obstruction := by
  obtain ⟨P⟩ := h.cover_splitting hp
  by_cases hs : GlobalSymmetry P.C.g
  · have he := P.C.einstein_of_constant hs.parallel.scalar_constant
    exact Or.inl ⟨P.toPresentation hs he,P.centered hs he⟩
  obtain ⟨d,hd,C,hC⟩ := P.C.obstruction hs
  have he := P.dim
  exact Or.inr ⟨d,by omega,fun hnc => hd.trans_lt (P.k_lt hnc),hC.ancient⟩

end Paper
end AncientKRF
end
