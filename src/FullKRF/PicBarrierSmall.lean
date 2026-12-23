import FullKRF.PicBarrierEntries
import FullKRF.PicBarrierBest

/-! # Uniform smallness of the horizontal derivative near the center of a normal test -/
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

namespace Isotropic
open scoped ComplexConjugate
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.Operator
open TwoPlanes
variable {x : M} {α δ L : ℝ} {d : ℕ}
local notation "Tx" => TangentSpace (𝓡 n) x
local notation "Cx" => TangentSpace (𝓡 n) x × TangentSpace (𝓡 n) x
variable {u v : TangentSpace (𝓡 n) x × TangentSpace (𝓡 n) x}
    {e : Module.Basis (Fin d) ℝ (TangentSpace (𝓡 n) x)}

open DifferentialGeometry.Geometry.Metric.TensorInner
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open Pinching
local notation "rnk" => Module.finrank ℝ (EuclideanSpace ℝ (Fin n))
local notation "Iₙ" => (𝓡 n)
local notation "gₜ" => F.S.metric t
namespace Deform

open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Connection.TensorNabla.Tensor0S.Algebra
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Analysis.Calculus
open Harnack.Jets Harnack.Local
open TensorNabla TensorNabla.Regularity
local notation "TF₁" => Tensor0SField (𝕜 := ℝ) (I := Iₙ) (M := M) (n := ∞) 1
local notation "Quad" => Fin 4 → Tensor0SField (𝕜 := ℝ) (I := Iₙ) (M := M) (n := ∞) 1
local notation "Fn" => C^∞⟮Iₙ,M;ℝ⟯
namespace Barrier

variable {B : Fin 4 → Tensor0SField (𝕜 := ℝ) (I := 𝓡 n) (M := M) (n := ∞) 1}
    {f : C^∞⟮𝓡 n,M;ℝ⟯} {K N C r ε a : ℝ}

open Harnack
local notation "Eₙ" => EuclideanSpace ℝ (Fin n)

theorem entries_compact {S : Set M} (F : AncientFlow Iₙ M) (ht : t < 0) (hS : IsCompact S)
    (B : Quad) (X : Fin rnk → SmoothField Iₙ M) (L : ℝ) :
    IsCompact (diskData F S t t L (fun s y u v => (y,entries (F.S.metric s) B X u v))) := by
  apply disk_compact F hS ht
  intro p τ m U V W Z hτ hm hs hU hV hW hZ
  refine hm.continuousAt.prodMk ?_
  unfold ContinuousAt entries
  refine tendsto_finsetSum Finset.univ fun i _ => ?_
  exact tendsto_const_nhds.mul ((((read_diff F (B 0) (X i) hτ hm hs hU).add
    (read_diff F (B 1) (X i) hτ hm hs hV)).add (read_diff F (B 2) (X i) hτ hm hs hW)).add
    (read_diff F (B 3) (X i) hτ hm hs hZ)).abs.tendsto

theorem Normal.small [NeZero n] (ht : t < 0) (h : Normal (gₜ) B x)
    (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 x, ∀ u v : TangentSpace Iₙ y × TangentSpace Iₙ y, 0 ≤ score (gₜ) B u v →
      ∀ w : Eₙ, |differential (gₜ) B u v (tangentConstInChart (I := Iₙ) x w y)| ≤ ε * ‖w‖ := by
  let b := Module.finBasis ℝ Eₙ
  let e := trivializationAt Eₙ (TangentSpace Iₙ : M → Type _) x
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  let W (i : Fin rnk) := tangentConstInChart (I := Iₙ) x (b i)
  have hW (i : Fin rnk) : ∀ᶠ y in 𝓝 x, ContMDiffAt Iₙ (𝓡 n).tangent ∞ (T% (W i)) y := by
    filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
    have hc := tangentConstInChart_contMDiffOn_baseSet (n := ∞) (I := Iₙ) x (b i)
    exact hc.contMDiffAt (e.open_baseSet.mem_nhds hy)
  choose X hX using fun i => Flat.localize (hW i)
  let β := Classical.arbitrary (SmoothBumpFunction Iₙ x)
  let S := tsupport (β : M → ℝ)
  obtain ⟨L,hL⟩ := radial_bound F ht β.hasCompactSupport B
  let A := diskData F S t t L (fun s y u v => (y,entries (F.S.metric s) B X u v))
  let D := A ∩ {q : M × ℝ | ε ≤ q.2}
  have hc : IsCompact D := (entries_compact F ht β.hasCompactSupport B X L).inter_right
    (isClosed_le continuous_const continuous_snd)
  have hn : x ∈ (Prod.fst '' D)ᶜ := by
    rintro ⟨_,⟨⟨s,hs,y,_,c,_,d,_,u,v,_,_,rfl⟩,hle⟩,he⟩
    change y = x at he
    subst y
    have he := hs.1.antisymm hs.2
    subst s
    change ε ≤ entries (gₜ) B X (x := x) (c • u) (d • v) at hle
    exact hε.not_ge (by simpa [entries,h.zero] using hle)
  filter_upwards [(hc.image continuous_fst).isClosed.isOpen_compl.mem_nhds hn,
    β.tsupport_mem_nhds,eventually_all.mpr hX] with y hy hS hV
  intro u v hv w
  refine (chart_bound _ _ x u v w X hV).trans
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg w))
  by_contra! hu
  obtain ⟨c,hc,d,hd,p,q,hp,hq,rfl,rfl⟩ := hL y hS u v hv
  exact hy ⟨(y,entries (gₜ) B X (x := y) (c • p) (d • q)),
    ⟨⟨t,⟨le_rfl,le_rfl⟩,y,hS,c,hc,d,hd,p,q,hp,hq,rfl⟩,hu.le⟩,rfl⟩

end Barrier

end Deform

end Isotropic

end Paper
end AncientKRF
end
