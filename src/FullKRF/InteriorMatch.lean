import FullKRF.StrongComponent

/-! # Returning a limiting factor assignment to a finite pair of marked charts -/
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

open PointedFactor CurvatureTrace Rigidity
open DifferentialGeometry.Geometry.Curvature.Bounds
attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

namespace Overlap
variable {n m : ℕ} {κ ε : ℝ}

namespace Interior
open ChartPoint Jet
variable {e : ℕ → ℝ} {q : ∀ i, Interior.{u} n m κ (e i)}
    (L : leftModels q) (hl : L.Fixed) (R : rightModels q) (hr : R.Fixed)
    {a r δ : ℝ}

def Good (p : Interior.{u} n m κ ε) (a r δ : ℝ) : Prop :=
  ∃ f : {j // a ≤ p.P.P.s j} → Fin p.Q.P.count, Function.Injective f ∧
    ∀ j, a/2 ≤ p.Q.P.s (f j) ∧ p.P.HolomorphicMatch p.Q j.val (f j) r ∧
      p.Strong j.val (f j) δ

include hl hr in
theorem realize (ha : 0 < a) (i : ℕ) (F : L.Assignment R)
    (top : ∀ j, a ≤ (q i).P.P.s (L.idx i j) → a ≤ (L.L j).scalar)
    (ratios : ∀ j : L.Active, a ≤ (L.L j).scalar →
      a/2 ≤ (q i).Q.P.s (R.idx i (F.f j)) ∧
      |(q i).Q.P.s (R.idx i (F.f j)) / (q i).P.P.s (L.idx i j) - 1| < r)
    (close : ∀ j : L.Active, (q i).Strong (L.idx i j) (R.idx i (F.f j)) δ) :
    (q i).Good a r δ := by
  let g := L.high i ha top
  refine ⟨R.idx i ∘ F.f ∘ g,(R.idx i).injective.comp (F.inj.comp g.injective),?_⟩
  intro j
  have he : L.idx i (g j) = j.val := (L.idx i).apply_symm_apply _
  have hd := ratios (g j) (top _ (by rw [he]; exact j.property))
  refine ⟨hd.1,?_,?_⟩
  · rw [← he]
    exact MarkedChart.match_factorAt (P := (q i).P) (Q := (q i).Q) (L.marked i) (R.marked i)
      (L.flows i) (R.flows i) (q i).src.model.p (q i).tgt.model.p (L.fixed i _)
      (R.fixed i _) (F.transport hl hr (g j) i) hd.2
  · rw [← he]
    exact close (g j)

include hl hr in
theorem one_good (ha : 0 < a) (hr' : 0 < r) (hδ : 0 < δ)
    (hs : ∀ i, Small n m (e i)) (he : Tendsto e atTop (𝓝 0)) :
    ∃ i, (q i).Good a r δ := by
  have h := Nat.hyperfilter_le_atTop
  have H := related q hs (he.mono_left h)
  obtain ⟨F,hF⟩ := assignment L hl R hr h H
  have hc : ∀ᶠ i in (hyperfilter ℕ), ∀ j : L.Active,
      (q i).Strong (L.idx i j) (R.idx i (F.f j)) δ :=
    eventually_all.mpr fun j => eventually_strong L hl R hr H _ _ (F.U j) (hF j) hδ
  obtain ⟨i,ht,hb,hd⟩ :=
    (((L.above ha).filter_mono h).and (((F.ratios ha hr').filter_mono h).and hc)).exists
  exact ⟨i,realize L hl R hr ha i F ht hb hd⟩

end Interior
end Overlap

end Paper
end AncientKRF
end
