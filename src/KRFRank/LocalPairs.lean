import KRFRank.NullHorizontalOver

/-! # The localized support condition and compactness over each compact subset -/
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

def SupportedForm (B : B₂) : Prop :=
  ∃ K : Set M, IsCompact K ∧ ∀ y ∉ K, ∀ z w, formAt B y z w = 0

structure LocalPairs (g : SmoothRiemannianMetric I M) (S : Set TP) : Prop where
  proper : ∀ K : Set M, IsCompact K → IsCompact (S ∩ {p | p.proj ∈ K})
  unit : ∀ p ∈ S, weight g p.proj p.left p.right = 1
  zero : ∀ x : M, ∃ u : TangentSpace I x, (⟨x,u,0⟩ : TP) ∈ S
  test : ∀ p ∈ S, ∀ (B : B₂) (f : Fn), SupportedForm B → (∀ y, 0 ≤ f y) →
    0 ≤ mixedOn B p - f p.proj →
    ∃ q ∈ S, mixedOn B p - f p.proj ≤ mixedOn B q - f q.proj ∧
      ∀ w, metricNabla0S g B q.proj (vec3 w q.left q.right) = mvfderiv (I := I) (f : M → ℝ) q.proj w

variable [SigmaCompactSpace M] {F : AncientFlow I M} {t : ℝ}

omit [BoundarylessManifold I M] in
theorem compact_nullPairs_over {K : Set M} (hK : IsCompact K) (hk : F.Kahler J) (ht : t < 0) :
    IsCompact (nullPairs (F.S.metric t) J ∩ {p | p.proj ∈ K}) := by
  let D := fun (s : ℝ) (y : M) (z w : TangentSpace I y) =>
    ((⟨y,z,w⟩ : TP),bisec (paperRm (F.S.metric s) y) (J y) z w)
  have hc : IsCompact (pairRangeOver F K t t D) := by
    apply pairRangeOver_compact F hK ht
    intro p τ b U Z hτ hb hs hu hz
    exact (TangentPair.slot_pair hb hu hz).prodMk
      (bisec_cont F hk hτ hb (fun q => (hs q).le) hu hz)
  let S := pairRangeOver F K t t D ∩ {q | q.2 = 0}
  have he : nullPairs (F.S.metric t) J ∩ {p | p.proj ∈ K} = Prod.fst '' S := by
    ext p
    constructor
    · intro hp
      exact ⟨D t p.proj p.left p.right,
        ⟨⟨t,⟨le_rfl,le_rfl⟩,p.proj,hp.2,p.left,p.right,hp.1.1,rfl⟩,hp.1.2⟩,rfl⟩
    rintro ⟨q,⟨⟨s,hs,y,hy,z,w,hw,rfl⟩,hz⟩,rfl⟩
    have hh : s = t := hs.2.antisymm hs.1
    subst s
    exact ⟨⟨hw,hz⟩,hy⟩
  rw [he]
  exact (hc.inter_right (isClosed_eq continuous_snd continuous_const)).image continuous_fst

theorem local_nullPairs [NeZero (Module.finrank ℝ E)]
    (hk : F.Kahler J) (hb : F.HasBK J) (ht : t < 0) :
    LocalPairs (F.S.metric t) (nullPairs (F.S.metric t) J) := by
  refine ⟨fun _ hK => compact_nullPairs_over hK hk ht,fun _ h => h.1,?_,?_⟩
  · intro y
    let g := F.S.metric t
    obtain ⟨e,he⟩ := exists_orthonormal_basis g y
    let i : Fin Rk := ⟨0,Nat.pos_of_ne_zero (NeZero.ne _)⟩
    refine ⟨e i,?_,?_⟩
    · change weight g y (e i) 0 = 1
      simp [weight,he]
    change bisec (paperRm g y) (J y) (e i) 0 = 0
    let h := (hk t ht.le).identities y
    rw [h.b_symm]
    have hz := h.bisec_smul (paperRm_smul g y) 0 (0 : TangentSpace I y) (e i)
    simpa using hz
  rintro p hp B f ⟨K,hK,hB⟩ hf hh
  have ho (y : M) (hy : y ∉ insert p.proj K) (u v) :
      formAt B y u v - f y ≤ formAt B p.proj p.left p.right - f p.proj := by
    rw [hB y (fun h => hy (mem_insert_of_mem _ h)) u v,zero_sub]
    exact (neg_nonpos.mpr (hf y)).trans hh
  obtain ⟨y,z,w,hw,hz,hv,hd⟩ := null_horizontal_over (hK.insert p.proj)
    (mem_insert p.proj K) hk hb ht hp.1 hp.2 B f ho
  exact ⟨⟨y,z,w⟩,⟨hw,hz⟩,hv,hd⟩

end AncientKRF.TwoPlanes
end
