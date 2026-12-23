import FullKRF.ComplexFrame
import DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.Riemannian
import DifferentialGeometry.Geometry.Metric.TensorInner.OrthonormalBasis

/-! # Continuity of the Kähler form along maps and fields over them -/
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
namespace FormPower


variable {Y : Type*} [TopologicalSpace Y] {f : Y → M}
  {v w : ∀ y, TangentSpace (𝓡 n) (f y)}

open scoped Bundle in
attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
omit [SigmaCompactSpace M] [T2Space M] in
theorem inner_along (G : SmoothRiemannianMetric (𝓡 n) M)
    (hv : Continuous (fun y => (⟨f y,v y⟩ : TangentBundle (𝓡 n) M)))
    (hw : Continuous (fun y => (⟨f y,w y⟩ : TangentBundle (𝓡 n) M))) :
    Continuous (fun y => G.inner (f y) (v y) (w y)) := by
  let cg : Bundle.ContinuousRiemannianMetric (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : M → Type _) := G.toContinuousRiemannianMetric
  let rb : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨cg.toRiemannianMetric⟩
  have h := Continuous.inner_bundle (F := EuclideanSpace ℝ (Fin n)) (B := M)
    (E := (TangentSpace (𝓡 n) : M → Type _)) (b := f) (v := v) (w := w) hv hw
  exact h

omit [SigmaCompactSpace M] [T2Space M] in
theorem expand_first (G : SmoothRiemannianMetric (𝓡 n) M) (J : TangentJ (𝓡 n) M)
    (a x : M) (hx : x ∈ smoothOrthoFrameNeighborhood (I := 𝓡 n) a)
    (v w : TangentSpace (𝓡 n) x) :
    form G J x v w = ∑ i, G.inner x v (smoothOrthoFrame G a i x) *
      G.inner x (J x (smoothOrthoFrame G a i x)) w := by
  let d := Module.finrank ℝ (EuclideanSpace ℝ (Fin n))
  let e : Fin d → TangentSpace (𝓡 n) x := fun i => smoothOrthoFrame G a i x
  have he (i j : Fin d) : G.inner x (e i) (e j) = if i = j then 1 else 0 := by
    let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
      ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
    exact smoothOrthoFrame_orthonormal G a hx i j
  have hi : LinearIndependent ℝ e := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have h := congrArg (fun z => G.inner x z (e j)) hc
    simpa [he] using h
  let b := basisOfLinearIndependentOfCardEqFinrank' _ hi (Fintype.card_fin d)
  have hb : ⇑b = e := coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _
  have ho (i j) : G.inner x (b i) (b j) = if i = j then 1 else 0 := by rw [hb]; exact he _ _
  have hh := congrArg ((form G J x).flip w) (b.sum_repr v)
  simp only [map_sum,map_smul,smul_eq_mul,
    Metric.basis_repr_eq_inner_of_orthonormal G b ho,hb] at hh
  exact hh.symm

omit [SigmaCompactSpace M] in
theorem form_along (k : IsKahler G J) (hf : Continuous f)
    (hv : Continuous (fun y => (⟨f y,v y⟩ : TangentBundle (𝓡 n) M)))
    (hw : Continuous (fun y => (⟨f y,w y⟩ : TangentBundle (𝓡 n) M))) :
    Continuous (fun y => form G J (f y) (v y) (w y)) := by
  rw [continuous_iff_continuousAt]
  intro y
  let a := f y
  let F := smoothOrthoFrame G a
  have ht : Continuous (fun z => ∑ i, G.inner (f z) (v z) (F i (f z)) *
      G.inner (f z) (J (f z) (F i (f z))) (w z)) := by
    apply continuous_finsetSum
    intro i _
    let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
      ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
    have hi := smoothOrthoFrame_smooth G a i
    exact (inner_along G (w := fun z => F i (f z)) hv (hi.continuous.comp hf)).mul
      (inner_along G (v := fun z => J (f z) (F i (f z))) ((k.smooth _ hi).continuous.comp hf) hw)
  apply ht.continuousAt.congr
  filter_upwards [hf.continuousAt (smoothOrthoFrameNeighborhood_mem_nhds (I := 𝓡 n) a)] with z hz
  exact (expand_first G J a (f z) hz (v z) (w z)).symm

end FormPower

end Paper
end AncientKRF
end
