import KRFRank.NullHorizontal
import KRFRank.HorizontalPairs

/-! # The null bisections form a compact horizontal set of pairs -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.TensorInner

open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Operator

namespace AncientKRF.TwoPlanes
open KahlerIdentities

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

set_option maxHeartbeats 1400000

set_option backward.isDefEq.respectTransparency false

variable {x : M} {u v : TangentSpace I x}
local notation "T₄" => TensorField.Tensor0SSpace 4 I

open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle
open TensorNabla TensorNabla.Regularity
open Set Filter
open scoped Topology

local notation "Rk" => Module.finrank ℝ E
variable {e : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x)}
    {c l : ℝ}

local notation "TP" => TangentPair I M
local notation "B₂" => Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 2
local notation "Fn" => C^∞⟮I,M;ℝ⟯
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
variable {B : Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 2}
    {S : Set (TangentPair I M)} {m : ℝ}


variable [SigmaCompactSpace M] {F : AncientFlow I M} {t : ℝ}

omit [BoundarylessManifold I M] in
theorem compact_nullPairs [CompactSpace M] (hk : F.Kahler J) (ht : t < 0) :
    IsCompact (nullPairs (F.S.metric t) J) := by
  let D := fun (s : ℝ) (y : M) (z w : TangentSpace I y) =>
    ((⟨y,z,w⟩ : TP),bisec (paperRm (F.S.metric s) y) (J y) z w)
  have hc : IsCompact (pairRange F t t D) := by
    apply pairRange_compact F ht
    intro p τ b U Z hτ hb hs hu hz
    exact (TangentPair.slot_pair hb hu hz).prodMk
      (bisec_cont F hk hτ hb (fun q => (hs q).le) hu hz)
  let S := pairRange F t t D ∩ {q | q.2 = 0}
  have he : nullPairs (F.S.metric t) J = Prod.fst '' S := by
    ext p
    constructor
    · intro hp
      exact ⟨D t p.proj p.left p.right,
        ⟨⟨t,⟨le_rfl,le_rfl⟩,p.proj,p.left,p.right,hp.1,rfl⟩,hp.2⟩,rfl⟩
    rintro ⟨q,⟨⟨s,hs,y,z,w,hw,rfl⟩,hz⟩,rfl⟩
    have hh : s = t := hs.2.antisymm hs.1
    subst s
    exact ⟨hw,hz⟩
  rw [he]
  exact (hc.inter_right (isClosed_eq continuous_snd continuous_const)).image continuous_fst

theorem horizontal_nullPairs [CompactSpace M] [NeZero (Module.finrank ℝ E)]
    (hk : F.Kahler J) (hb : F.HasBK J) (ht : t < 0) :
    HorizontalPairs (F.S.metric t) (nullPairs (F.S.metric t) J) := by
  refine ⟨compact_nullPairs hk ht,fun _ h => h.1,?_,?_⟩
  · intro y
    let g := F.S.metric t
    obtain ⟨e,he⟩ := exists_orthonormal_basis g y
    let i : Fin Rk := ⟨0,Nat.pos_of_ne_zero (NeZero.ne _)⟩
    refine ⟨⟨y,e i,0⟩,⟨?_,?_⟩,rfl⟩
    · change weight g y (e i) 0 = 1
      simp [weight,he]
    change bisec (paperRm g y) (J y) (e i) 0 = 0
    let h := (hk t ht.le).identities y
    rw [h.b_symm]
    have hz := h.bisec_smul (paperRm_smul g y) 0 (0 : TangentSpace I y) (e i)
    simpa using hz
  intro p hp B f
  obtain ⟨y,z,w,hw,hz,hv,hd⟩ := null_horizontal hk hb ht hp.1 hp.2 B f
  exact ⟨⟨y,z,w⟩,⟨hw,hz⟩,hv,hd⟩


end AncientKRF.TwoPlanes
end
