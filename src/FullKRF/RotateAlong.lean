import FullKRF.AlongDerivative

/-! # Smoothness of the ambient complex structure on fields along a map -/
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

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y]
  {f : Y → M}
  {v w : ∀ z, TangentSpace (𝓡 n) (f z)}
omit [SigmaCompactSpace M]

variable {p : Y}
attribute [local instance] localTwo localOne


omit [T2Space M] in
theorem metric_test (G : SmoothRiemannianMetric (𝓡 n) M) {x : M}
    {u v : TangentSpace (𝓡 n) x} (h : ∀ w, G.inner x u w = G.inner x v w) : u = v := by
  by_contra he
  have ht := G.pos x _ (sub_ne_zero.mpr he)
  rw [map_sub,G.symm x _ u,G.symm x _ v,h,sub_self] at ht
  exact lt_irrefl _ ht

omit [T2Space M] in
theorem rotate_expand (G : SmoothRiemannianMetric (𝓡 n) M) (J : TangentJ (𝓡 n) M)
    (a x : M) (hx : x ∈ smoothOrthoFrameNeighborhood (I := 𝓡 n) a)
    (u : TangentSpace (𝓡 n) x) :
    J x u = ∑ i, G.inner x u (smoothOrthoFrame G a i x) • J x (smoothOrthoFrame G a i x) := by
  apply metric_test G
  intro w
  rw [G.symm x (∑ _, _) w]
  rw [map_sum]
  refine (expand_first G J a x hx u w).trans ?_
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,smul_eq_mul,G.symm x w]

theorem Along.rotate (hv : Along (n := n) I f v) (k : IsKahler G J)
    (hf : ContMDiff I (𝓡 n) ∞ f) :
    Along (n := n) I f (fun z => J (f z) (v z)) := by
  intro y
  let a := f y
  let F := smoothOrthoFrame G a
  let u := fun (i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))) (z : Y) =>
    G.inner (f z) (v z) (F i (f z)) • J (f z) (F i (f z))
  have hu : Along (n := n) I f (fun z => ∑ i, u i z) := by
    apply ContMDiff.sum_bundle (F := EuclideanSpace ℝ (Fin n))
      (V := (TangentSpace (𝓡 n) : M → Type _)) hf (u := u) Finset.univ
    intro i _
    let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
      ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
    have hi := smoothOrthoFrame_smooth G a i
    exact (hv.inner_smooth (w := fun z => F i (f z)) (hi.comp hf) G).smul_bundle
      (V := (TangentSpace (𝓡 n) : M → Type _)) (F := EuclideanSpace ℝ (Fin n)) (b := f)
      (s := fun z => J (f z) (F i (f z))) ((k.smooth _ hi).comp hf)
  apply (hu y).congr_of_eventuallyEq
  filter_upwards [hf.continuous.continuousAt
    (smoothOrthoFrameNeighborhood_mem_nhds (I := 𝓡 n) a)] with z hz
  exact congrArg (fun t => (⟨f z,t⟩ : TangentBundle (𝓡 n) M)) (rotate_expand G J a _ hz (v z))

end FormPower

end Paper
end AncientKRF
end
