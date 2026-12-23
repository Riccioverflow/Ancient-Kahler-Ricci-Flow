import KRFRank.ExtendIso
import KRFRank.Early
import KRFRank.Descent

/-! # From local geodesic reflections to fixed Hermitian symmetries -/
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Topology.Covering
open DifferentialGeometry.Topology.Covering.UniversalCover

namespace AncientKRF
open DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [T2Space M]


namespace Symmetry
open Geodesic.Naturality.LocalIsometry

local notation "I" => 𝓡 n
variable {g : SmoothRiemannianMetric (𝓡 n) M} {p : M} {s r : M ≃ₘ⟮𝓡 n,𝓡 n⟯ M}

open Filter TopologicalSpace
open scoped Topology

variable {U : Set M} {a b : M → M}



def LocalReflection (g : SmoothRiemannianMetric (𝓡 n) M) (p : M) : Prop :=
  ∃ a : M → M, (∀ᶠ x in 𝓝 p, IsoAt g x a) ∧ a p = p ∧
    ∀ z : TangentSpace (𝓡 n) p, mfderiv (𝓡 n) (𝓡 n) a p z = -z

omit [T2Space M] in
theorem square_iso (ha : ∀ x, IsoAt g x a) (x : M) : IsoAt g x (a ∘ a) := by
  refine ⟨(ha x).1.comp I M (ha _).1,?_⟩
  intro v w
  have h := mfderiv_comp_apply x ((ha (a x)).1.mdifferentiableAt (by simp))
    ((ha x).1.mdifferentiableAt (by simp))
  rw [h,h]
  exact ((ha x).2 _ _).trans ((ha (a x)).2 _ _)

theorem involution [PreconnectedSpace M] (ha : ∀ x, IsoAt g x a)
    (hp : a p = p) (hd : ∀ z : TangentSpace I p, mfderiv I I a p z = -z) :
    Function.Involutive a := by
  have hi (x : M) : IsoAt g x id := by
    refine ⟨(Diffeomorph.refl I M ∞).isLocalDiffeomorph x,?_⟩
    intro v w
    rw [mfderiv_id]
    rfl
  have h : EqOn (a ∘ a) id univ := by
    apply rigid_open isOpen_univ isPreconnected_univ (mem_univ p)
      (fun x _ => square_iso ha x) (fun x _ => hi x)
    · exact (congrArg a hp).trans hp
    apply ContinuousLinearMap.ext
    intro v
    rw [mfderiv_comp_apply p ((ha (a p)).1.mdifferentiableAt (by simp))
      ((ha p).1.mdifferentiableAt (by simp)),mfderiv_id,hd]
    let D (y : M) : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      mfderiv I I a y
    change D (a p) (-v) = v
    rw [hp,map_neg]
    exact (congrArg Neg.neg (hd v)).trans (neg_neg v)
  exact fun x => h (mem_univ x)

theorem ExtendsLocally.reflect [SimplyConnectedSpace M] (h : ExtendsLocally g)
    (hr : LocalReflection g p) : ∃ s, Reflection g p s := by
  obtain ⟨a,ha,hp,hd⟩ := hr
  obtain ⟨b,hb,he⟩ := h.global ha
  have hp' : b p = p := (congrArg Prod.fst he).trans hp
  have hd' (z : TangentSpace I p) : mfderiv I I b p z = -z :=
    (DFunLike.congr_fun (congrArg Prod.snd he) z).trans (hd z)
  have hi := involution hb hp' hd'
  have hs := (show IsLocalDiffeomorph I I ∞ b from fun x => (hb x).1).contMDiff
  let s : M ≃ₘ⟮I,I⟯ M :=
    { toFun := b
      invFun := b
      left_inv := hi
      right_inv := hi
      contMDiff_toFun := hs
      contMDiff_invFun := hs }
  refine ⟨s,hp',hd',?_⟩
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  rw [pullbackMetricCross_inner]
  exact ((hb x).2 v w).symm

variable [SigmaCompactSpace M] [ConnectedSpace M] [CompactSpace M] [NeZero n]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {κ : ℝ}

theorem compact_of_local (h : F.KappaSolution J κ)
    (hl : ∀ p : M, ∀ t ≤ 0, ∃ a ≤ t,
      ExtendsLocally (F.S.metric a) ∧ LocalReflection (F.S.metric a) p) :
    CompactHermitianSymmetric F J := by
  let : SimplyConnectedSpace M := h.simply_of_compact
  apply (compact_iff_early h).mpr
  intro p t ht
  obtain ⟨a,ha,he,hr⟩ := hl p t ht
  exact ⟨a,ha,he.reflect hr⟩

end Symmetry
end AncientKRF
end
