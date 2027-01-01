module

public import CoreLean.WilsonLoop.Core.ActionFamily
public import CoreLean.WilsonLoop.GaugeGroup.RepresentationExtension
public import CoreLean.WilsonLoop.Proof.NewInsertions

/-!
# Holomorphy of the represented transports on pairs — [WL] `lem:new-insertions`

The transports of a pair `(𝐔, 𝐉)` along the intervals of a group, in the representations of the
loops, are among the factors of a new insertion, and [WL] `lem:new-insertions` uses that they are
holomorphic in the pair. At a configuration with values in the complexified group the
representation is its holomorphic extension (`UnitaryRep.extension`), whose matrix coefficients are
regular functions, that is polynomials in the entries of `g` and of `g⁻¹`.

## Main statements

* `HolomorphicOnSet.list_prod`, `HolomorphicOnSet.of_matrix_entry`: products along a list and
  matrices of holomorphic functions.
* `PairOn.holomorphicOn_val`: the value of the configuration of a pair at an oriented bond.
* `PairOn.holomorphicOn_comp_val_of_mem_regularFunctions`: a regular function of this value.
* `UnitaryRep.holomorphicOn_val_of_extension`, `UnitaryRep.holomorphicOn_prod_val_of_extension`:
  the representation of the value at one bond, and of the transport along a list of bonds.
* `UnitaryRep.holomorphicOn_tprod_transport_of_extension`: the tensor of the transports along a
  finite family of arcs.

## Implementation notes

The extension is defined on the Zariski closure of `G` only. The statements take a function `T` on
all invertible matrices which agrees with the extension on the closure, and ask that the values of
the configurations of `D` at the bonds in question lie in the closure. Nothing is assumed on `T`
off the closure, or on the pairs off `D`.

## References

[WL] `eq:production-space`, `lem:new-insertions`, `lem:complexified-covariance`; Supplement
`def:letters`.
-/

@[expose] public section

open Matrix.GeneralLinearGroup PiTensorProduct
open scoped Matrix.Norms.L2Operator TensorProduct

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### Products along lists and matrices -/

section HolomorphicOnSet

variable {P E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {e : P → E} {M D : Set P}

/-- The product along a list of functions which are holomorphic on a set is holomorphic on it, with
values in a normed algebra. The order of the factors is that of the list. -/
theorem HolomorphicOnSet.list_prod {β 𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]
    {f : β → P → 𝔸} {l : List β} (hf : ∀ b ∈ l, HolomorphicOnSet e M D (f b)) :
    HolomorphicOnSet e M D fun p ↦ (l.map (f · p)).prod := by
  induction l with
  | nil => simpa using holomorphicOnSet_const (1 : 𝔸)
  | cons b l ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (hf b List.mem_cons_self).mul (ih fun c hc ↦ hf c (List.mem_cons_of_mem b hc))

/-- A matrix of functions which are holomorphic on a set is holomorphic on it. -/
theorem HolomorphicOnSet.of_matrix_entry {m : Type*} [Fintype m] [DecidableEq m]
    {f : P → Matrix m m ℂ} (hf : ∀ i j, HolomorphicOnSet e M D fun p ↦ f p i j) :
    HolomorphicOnSet e M D f :=
  (HolomorphicOnSet.pi fun i ↦ HolomorphicOnSet.pi (hf i)).comp_differentiable
    (LinearMap.toContinuousLinearMap
      (Matrix.ofLinearEquiv ℂ : (m → m → ℂ) ≃ₗ[ℂ] Matrix m m ℂ).toLinearMap).differentiable

end HolomorphicOnSet

/-! ### Regular functions of the value at an oriented bond -/

namespace PairOn

variable {N n : ℕ} [NeZero n] {X : Finset (Site n)} {G : GaugeGroup N} {D : Set (PairOn N X)}

/-- The value of the configuration of a pair at an oriented bond is holomorphic. -/
theorem holomorphicOn_val (b : Bond n) :
    HolomorphicOn G D fun q ↦ (q.toConfig.val b : Matrix (Fin N) (Fin N) ℂ) := by
  unfold Config.val
  split_ifs
  exacts [holomorphicOn_toConfig _ _, holomorphicOn_toConfig_inv _ _]

/-- **A regular function of the value of the configuration of a pair at an oriented bond is
holomorphic**, on every set of pairs. -/
theorem holomorphicOn_comp_val_of_mem_regularFunctions (b : Bond n)
    {f : C(GL (Fin N) ℂ, ℂ)} (hf : f ∈ regularFunctions (Fin N) ℂ) :
    HolomorphicOn G D fun q ↦ f (q.toConfig.val b) := by
  have hentry {F : PairOn N X → Matrix (Fin N) (Fin N) ℂ} (hF : HolomorphicOn G D F)
      (i j : Fin N) : HolomorphicOn G D fun q ↦ F q i j :=
    hF.comp_differentiable (Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap.differentiable
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨p, rfl⟩ | ⟨p, rfl⟩ := hf
    · exact hentry (holomorphicOn_val b) p.1 p.2
    · simpa only [Config.val_rev, invEntry_apply] using hentry (holomorphicOn_val b.rev) p.1 p.2
  | algebraMap r => exact holomorphicOnSet_const r
  | add f₁ f₂ _ _ h₁ h₂ => exact h₁.add h₂
  | mul f₁ f₂ _ _ h₁ h₂ => exact h₁.mul h₂

end PairOn

/-! ### The represented transports -/

namespace UnitaryRep

variable {N n : ℕ} [NeZero n] {G : GaugeGroup N} [CompactSpace G.carrier]
  {X : Finset (Site n)} {D : Set (PairOn N X)}

section

variable {d : ℕ} (π : UnitaryRep G d) {T : GL (Fin N) ℂ → Matrix (Fin d) (Fin d) ℂ}

/-- **The representation of the value at an oriented bond is holomorphic on `D`**, if the
configurations of `D` have their value at this bond in the Zariski closure of `G` and `T` is the
extension of `π` there. -/
theorem holomorphicOn_val_of_extension
    (hT : ∀ g : zariskiClosure G.carrier, T g = π.extension g) {b : Bond n}
    (hD : ∀ q ∈ D, q.toConfig.val b ∈ zariskiClosure G.carrier) :
    PairOn.HolomorphicOn G D fun q ↦ T (q.toConfig.val b) := by
  refine HolomorphicOnSet.of_matrix_entry fun i j ↦ ?_
  obtain ⟨f, hf, hfe⟩ := π.exists_mem_regularFunctions_extension_eq i j
  refine (PairOn.holomorphicOn_comp_val_of_mem_regularFunctions b hf).congr fun q hq ↦ ?_
  simpa only [hfe] using (congrFun₂ (hT ⟨_, hD q hq⟩) i j).symm

/-- **The represented transport along a list of oriented bonds is holomorphic on `D`**, if the
configurations of `D` have their values at the bonds of the list in the Zariski closure of `G` and
`T` is the extension of `π` there ([WL] `lem:new-insertions`; Supplement `def:letters`(i), the
transport of a traversal). -/
theorem holomorphicOn_prod_val_of_extension
    (hT : ∀ g : zariskiClosure G.carrier, T g = π.extension g) {l : List (Bond n)}
    (hD : ∀ q ∈ D, ∀ b ∈ l, q.toConfig.val b ∈ zariskiClosure G.carrier) :
    PairOn.HolomorphicOn G D fun q ↦ (l.map fun b ↦ T (q.toConfig.val b)).prod :=
  HolomorphicOnSet.list_prod fun b hb ↦
    π.holomorphicOn_val_of_extension hT fun q hq ↦ hD q hq b hb

end

/-- **The tensor of the represented transports along a finite family of arcs is holomorphic on
`D`** ([WL] `lem:new-insertions`, "the transports are entire functions"). That the configurations
of `D` have their values at the bonds of the arcs in the Zariski closure of `G` is assumed here; the
pairs of [WL] `eq:production-space` have values in the complexified group, which lies in it. The
configuration of a pair is continued by `1` off the bonds of `X`, so the function is the tensor of
the transports of the source only if all the bonds of the arcs lie in `X`; the statement holds
without this. -/
theorem holomorphicOn_tprod_transport_of_extension {κ : Type*} {γ : κ → List (Bond n)}
    {d : κ → ℕ} (π : ∀ i, UnitaryRep G (d i)) (S : Finset (Σ i, CyclicArc (γ i).length))
    (D : Set (PairOn N X)) (T : ∀ i, GL (Fin N) ℂ → Matrix (Fin (d i)) (Fin (d i)) ℂ)
    (hT : ∀ i (g : zariskiClosure G.carrier), T i g = (π i).extension g)
    (hD : ∀ q ∈ D, ∀ I ∈ S, ∀ b ∈ CyclicArc.elems (γ I.1) I.2,
      q.toConfig.val b ∈ zariskiClosure G.carrier) :
    PairOn.HolomorphicOn G D fun q ↦ ⨂ₜ[ℂ] I : S,
      ((CyclicArc.elems (γ I.1.1) I.1.2).map fun b ↦ T I.1.1 (q.toConfig.val b)).prod :=
  PairOn.HolomorphicOn.continuousMultilinearMap_comp (ι := S) (tprodL ℂ) fun I ↦
    (π I.1.1).holomorphicOn_prod_val_of_extension (hT I.1.1) fun q hq ↦ hD q hq I I.2

end UnitaryRep

end CoreLean.WilsonLoop
