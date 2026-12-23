import KRFIdentify.Charts
import DifferentialGeometry.Geometry.Metric.Product

/-! # Multiplying pointed approximations and restricting to subsequences -/
noncomputable section
open Bundle Manifold Filter Set
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence
namespace AncientKRF.Identify
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

universe u
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M N : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]
  {g : SmoothRiemannianMetric I M} {h : ℕ → SmoothRiemannianMetric I N}
  {p : M} {q : N} {D : ℕ → PartialDiffeomorph I I M N ∞}

universe v
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {A : Type*} [TopologicalSpace A] {J : ModelWithCorners ℝ F A} [J.Boundaryless]
  {X Y : Type v} [TopologicalSpace X] [ChartedSpace A X] [IsManifold J ∞ X]
  [T2Space X] [TopologicalSpace Y] [ChartedSpace A Y] [IsManifold J ∞ Y] [T2Space Y]
  {k : SmoothRiemannianMetric J X} {l : ℕ → SmoothRiemannianMetric J Y}
  {r : X} {s : Y} {B : ℕ → PartialDiffeomorph J J X Y ∞}

def productMap (a : PartialDiffeomorph I I M N ∞) (b : PartialDiffeomorph J J X Y ∞) :
    PartialDiffeomorph (I.prod J) (I.prod J) (M × X) (N × Y) ∞ where
  toPartialEquiv := a.toPartialEquiv.prod b.toPartialEquiv
  open_source := a.open_source.prod b.open_source
  open_target := a.open_target.prod b.open_target
  contMDiffOn_toFun := a.contMDiffOn.prodMap b.contMDiffOn
  contMDiffOn_invFun := a.symm.contMDiffOn.prodMap b.symm.contMDiffOn

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [T2Space N] in
theorem Charts.reindex (c : Charts g p h q D) {σ : ℕ → ℕ} (hs : Tendsto σ atTop atTop) :
    Charts g p (fun i => h (σ i)) q (fun i => D (σ i)) :=
  ⟨fun i => c.center (σ i), fun K hK L hL => hs.eventually (c.bound K hK L hL)⟩

omit [I.Boundaryless] [J.Boundaryless] in
theorem Charts.prod (a : Charts g p h q D) (b : Charts k r l s B) :
    Charts (g.prod k) (p,r) (fun i => (h i).prod (l i)) (q,s)
      (fun i => productMap (D i) (B i)) := by
  refine ⟨fun i => Prod.ext (a.center i) (b.center i),?_⟩
  intro K hK L hL
  filter_upwards [a.bound _ (hK.image continuous_fst) L hL,
    b.bound _ (hK.image continuous_snd) L hL] with i ha hb
  refine ⟨fun z hz => ⟨ha.1 (mem_image_of_mem _ hz),hb.1 (mem_image_of_mem _ hz)⟩,?_⟩
  intro z hz v
  have hu := ha.2 z.1 (mem_image_of_mem _ hz) v.1
  have hv := hb.2 z.2 (mem_image_of_mem _ hz) v.2
  have hd := (D i).mdifferentiableAt (by decide) (ha.1 (mem_image_of_mem Prod.fst hz))
  have he := (B i).mdifferentiableAt (by decide) (hb.1 (mem_image_of_mem Prod.snd hz))
  have hmap : ⇑(productMap (D i) (B i)) = Prod.map (D i) (B i) := rfl
  dsimp only
  rw [hmap,mfderiv_prodMap hd he,SmoothRiemannianMetric.prod_inner,
    SmoothRiemannianMetric.prod_inner,mul_add,mul_add]
  exact ⟨add_le_add hu.1 hv.1,add_le_add hu.2 hv.2⟩

end AncientKRF.Identify
end
