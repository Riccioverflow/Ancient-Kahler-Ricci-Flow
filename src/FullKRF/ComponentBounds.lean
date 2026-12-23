import FullKRF.OpenKahler
import FullKRF.Paper211
import DifferentialGeometry.Geometry.Operator.Restriction

/-! # Noncollapsing and the order of the fundamental group on individual components -/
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

open TopologicalSpace
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Comparison.Volume

theorem open_noncollapsed (h : SliceNoncollapsed G κ) (U : Opens M) [SigmaCompactSpace U]
    (hu : IsClosed (U : Set M)) : SliceNoncollapsed (G.restrictOpen U) κ := by
  let : IsManifold (𝓡 n) 1 M := IsManifold.of_le (I := 𝓡 n) (n := ∞) (by decide)
  refine ⟨h.1,?_⟩
  intro p r hr hb
  have he := riemannianBallOf_eq_image_restrictOpen_of_isClosed G U hu p r
  have hs : riemannianBallOf G p.val r ⊆ U := by
    rw [he]
    exact fun _ ⟨z,_,hz⟩ => hz ▸ z.property
  rw [riemannianVolumeMeasure_ball_restrictOpen_eq_of_subset G U p r hs]
  apply h.2 p.val r hr
  rw [he]
  rintro _ ⟨z,hz,rfl⟩
  rw [← RicciRestriction.metricScalarAt_restrictOpen G U z]
  exact hb z hz

theorem open_shrinker {f : C^∞⟮𝓡 n,M;ℝ⟯} (h : RicciShrinker G f)
    (U : Opens M) [SigmaCompactSpace U] (hu : IsClosed (U : Set M)) :
    ∃ g, RicciShrinker (G.restrictOpen U) g := by
  let : IsManifold (𝓡 n) 1 M := IsManifold.of_le (I := 𝓡 n) (n := ∞) (by decide)
  let : IsManifold (𝓡 n) 2 M := IsManifold.of_le (I := 𝓡 n) (n := ∞) (by decide)
  let g : C^∞⟮𝓡 n,U;ℝ⟯ := ⟨fun z => f z.val,f.contMDiff.comp
    (isLocalDiffeomorph_subtype_val (I := 𝓡 n) U).contMDiff⟩
  refine ⟨g,h.complete.restrictOpen U hu,?_,?_⟩
  · intro x v w
    change ricciTensor _ x v w + hessFun (G.restrictOpen U) (fun y : U => f y.val) x v w = _
    rw [RicciRestriction.ricciTensor_restrictOpen,hessFun_restrictOpen_of_contMDiff G U f f.contMDiff]
    simp only [mfderiv_subtype_val_apply]
    exact h.equation x.val v w
  · intro x
    have he := gradFun_restrictOpen G U f x (f.contMDiff.mdifferentiable (by simp) _)
    rw [mfderiv_subtype_val_apply] at he
    rw [RicciRestriction.metricScalarAt_restrictOpen]
    change metricScalarAt G x.val +
      G.inner x.val (gradFun (G.restrictOpen U) (fun y : U => f y.val) x)
        (gradFun (G.restrictOpen U) (fun y : U => f y.val) x) = f x.val
    rw [he]
    exact h.normalized x.val

/-- Every loop at the basepoint stays inside its component. -/
theorem component_loops {X : Type u} [TopologicalSpace X] (x : X) :
    Function.Surjective (FundamentalGroup.map
      (⟨Subtype.val,continuous_subtype_val⟩ : C(connectedComponent x,X))
      (⟨x,mem_connectedComponent⟩ : connectedComponent x)) := by
  rintro ⟨p⟩
  induction p using Path.Homotopic.Quotient.ind with
  | mk γ =>
    have hc (t) : γ t ∈ connectedComponent x :=
      (isConnected_range γ.continuous).subset_connectedComponent γ.source_mem_range ⟨t,rfl⟩
    let z : connectedComponent x := ⟨x,mem_connectedComponent⟩
    let δ : Path z z := ⟨⟨fun t => ⟨γ t,hc t⟩,γ.continuous.subtype_mk hc⟩,
      Subtype.ext γ.source,Subtype.ext γ.target⟩
    refine ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ),?_⟩
    apply CategoryTheory.End.ext
    change Path.Homotopic.Quotient.mk (δ.map continuous_subtype_val) = Path.Homotopic.Quotient.mk γ
    congr 1

/-- Lemma 2.4 for any basepoint, even if the manifold has several components. -/
theorem lemma_2_4_at {f : C^∞⟮𝓡 n,M;ℝ⟯} (h : RicciShrinker G f)
    (nc : SliceNoncollapsed G κ) (p : M) :
    Finite (FundamentalGroup M p) ∧
      (Nat.card (FundamentalGroup M p) : ℝ) ≤ commonBound n κ := by
  let U := connectedComponentOpen (I := 𝓡 n) p
  have hu : IsClosed (U : Set M) := isClosed_connectedComponent
  let : SigmaCompactSpace U := hu.isClosedEmbedding_subtypeVal.sigmaCompactSpace
  let : ConnectedSpace U := connectedComponentOpen_connectedSpace (I := 𝓡 n) p
  let x : U := connectedComponentPoint (I := 𝓡 n) p
  obtain ⟨g,hg⟩ := open_shrinker h U hu
  have hc := open_noncollapsed nc U hu
  let : Finite (FundamentalGroup (connectedComponent p) ⟨p,mem_connectedComponent⟩) :=
    hg.finite_pi_one hc x
  have surj := component_loops p
  refine ⟨Finite.of_surjective _ surj,le_trans ?_ (hg.common_bound hc x)⟩
  have hb := Nat.card_le_card_of_surjective _ surj
  exact Nat.cast_le.mpr hb

end Paper
end AncientKRF
end
