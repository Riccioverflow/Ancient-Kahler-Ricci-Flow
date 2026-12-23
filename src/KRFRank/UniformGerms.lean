import KRFRank.Monodromy
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.Linarith

/-! # Uniform extension and uniqueness for germs of functions -/
noncomputable section
open Set Filter
open scoped Topology

namespace AncientKRF.Continuation
variable {X Y : Type*} [MetricSpace X] {r : ℝ}
  {P : X → (X → Y) → Prop} {x : X} {f g : X → Y}

structure UniformExtension (r : ℝ) (P : X → (X → Y) → Prop) : Prop where
  pos : 0 < r
  congr : ∀ {x f g}, P x f → f =ᶠ[𝓝 x] g → P x g
  extend : ∀ {x f}, P x f → ∃ g, f =ᶠ[𝓝 x] g ∧ Branch P (Metric.ball x r) g
  unique : ∀ {U : Set X}, IsOpen U → IsPreconnected U → ∀ {x}, x ∈ U →
    ∀ {f g}, Branch P U f → Branch P U g → f =ᶠ[𝓝 x] g → EqOn f g U

namespace UniformExtension
variable {u v : X → Y × Set (X → Y)}


def record (f : X → Y) (x : X) : Y × Set (X → Y) := (f x,{g | f =ᶠ[𝓝 x] g})

def Valid (P : X → (X → Y) → Prop) (x : X) (u : X → Y × Set (X → Y)) : Prop :=
  ∀ᶠ y in 𝓝 x, P y (Prod.fst ∘ u) ∧ u y = record (Prod.fst ∘ u) y

theorem record_eq : record f x = record g x ↔ f =ᶠ[𝓝 x] g := by
  constructor
  · intro he
    have h : g ∈ (record g x).2 := EventuallyEq.rfl
    rwa [← he] at h
  intro h
  refine Prod.ext h.eq_of_nhds (Set.ext fun k => ?_)
  exact ⟨fun e => h.symm.trans e,fun e => h.trans e⟩

theorem valid (h : UniformExtension r P) (hf : P x f) : Valid P x (record f) := by
  obtain ⟨g,he,hg⟩ := h.extend hf
  filter_upwards [Metric.ball_mem_nhds x h.pos,eventually_eventually_nhds.mpr he] with y hy hy'
  exact ⟨h.congr (hg y hy) (EventuallyEq.symm hy'),rfl⟩

theorem available [PreconnectedSpace X] (h : UniformExtension r P) (hf : P x f) :
    ∀ y, ∃ g, P y g := by
  let U := {y | ∃ g, P y g}
  have hstep {y z} (hy : y ∈ U) (hz : dist z y < r) : z ∈ U := by
    obtain ⟨g,hg⟩ := hy
    obtain ⟨a,_,ha⟩ := h.extend hg
    exact ⟨a,ha z hz⟩
  have ho : IsOpen U := Metric.isOpen_iff.mpr fun y hy => ⟨r,h.pos,fun _ hz => hstep hy hz⟩
  have hc : IsOpen Uᶜ := by
    refine Metric.isOpen_iff.mpr fun y hy => ⟨r,h.pos,fun z hz h' => hy (hstep h' ?_)⟩
    rw [dist_comm]
    exact hz
  have he : U = univ := IsClopen.eq_univ ⟨isOpen_compl_iff.mp hc,ho⟩ ⟨x,f,hf⟩
  exact fun y => show y ∈ U by rw [he]; trivial

theorem system [PreconnectedSpace X] [LocallyConnectedSpace X]
    (h : UniformExtension r P) (hf : P x f) : System (Valid P) := by
  constructor
  · intro y
    obtain ⟨g,hg⟩ := h.available hf y
    exact ⟨_,h.valid hg⟩
  · exact fun hu => eventually_eventually_nhds.mpr hu
  · intro y u v hu hv he
    have hh := record_eq.mp (hu.self_of_nhds.2.symm.trans (he.trans hv.self_of_nhds.2))
    filter_upwards [hu,hv,eventually_eventually_nhds.mpr hh] with z hz hz' he'
    exact hz.2.trans ((record_eq.mpr he').trans hz'.2.symm)
  intro a
  obtain ⟨U,hU,ho,ha,hc⟩ := locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp
    (inferInstance : LocallyConnectedSpace X) a _ (Metric.ball_mem_nhds a (half_pos h.pos))
  refine ⟨U,ha,ho,?_,?_⟩
  · intro y hy u hu
    obtain ⟨g,he,hg⟩ := h.extend hu.self_of_nhds.1
    refine ⟨record g,fun z hz => h.valid (hg z ?_), (record_eq.mpr he.symm).trans hu.self_of_nhds.2.symm⟩
    rw [Metric.mem_ball]
    linarith only [dist_triangle_right z y a,Metric.mem_ball.mp (hU hz),Metric.mem_ball.mp (hU hy)]
  intro u v hu hv y hy he
  have hh := record_eq.mp ((hu y hy).self_of_nhds.2.symm.trans
    (he.trans (hv y hy).self_of_nhds.2))
  have heq : EqOn (Prod.fst ∘ u) (Prod.fst ∘ v) U := h.unique ho hc.2 hy
    (fun z hz => (hu z hz).self_of_nhds.1) (fun z hz => (hv z hz).self_of_nhds.1) hh
  intro z hz
  exact (hu z hz).self_of_nhds.2.trans
    ((record_eq.mpr (heq.eventuallyEq_of_mem (ho.mem_nhds hz))).trans (hv z hz).self_of_nhds.2.symm)

theorem global [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    (h : UniformExtension r P) (hf : P x f) :
    ∃ g, f =ᶠ[𝓝 x] g ∧ ∀ y, P y g := by
  obtain ⟨u,he,hu⟩ := (h.system hf).global (h.valid hf)
  have hv (y) : P y (Prod.fst ∘ u) ∧ u y = record (Prod.fst ∘ u) y := by
    obtain ⟨v,hv,e⟩ := hu y
    have hh : Prod.fst ∘ u =ᶠ[𝓝 y] Prod.fst ∘ v := e.mono fun _ h' => congrArg Prod.fst h'
    exact ⟨h.congr hv.self_of_nhds.1 hh.symm,e.eq_of_nhds.trans
      (hv.self_of_nhds.2.trans (record_eq.mpr hh.symm))⟩
  exact ⟨_,record_eq.mp (he.symm.trans (hv x).2),fun y => (hv y).1⟩

end UniformExtension
end AncientKRF.Continuation
end
