module

public import CoreLean.WilsonLoop.Core.WordExpansionStep
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Module.Multilinear.Basic
public import CoreLean.WilsonLoop.Proof.GroupTensorParity

/-!
# The tensor of a group without members in the word expansion

## Main results

* `IsArcFamily.groupTensor_eq_localisationGroupTensor` identifies the coefficient of a
  block of free factors with the tensor in the restricted field variable.
* `IsArcFamily.norm_groupTensor_le` and `IsArcFamily.norm_groupTensor_parity` give
  [WL] `lem:tensor-size` and `lem:tensor-parity` for this block.

## Implementation notes

The word expansion keeps the factors separate until gluing. Its projective tensor product
has two indices, a factor and a place of that factor. For a free factor there is just one
place (`familyFactorPlaces_inl_of_notMem`). Thus the dependent sum of these places counts each
fine bond occurrence once, including repeated traversals. The contraction is the composition
of the two tensor products.

## References

[WL] `lem:word-expansion`, `eq:epsilon-h`, `eq:tensor-size`, `eq:tensor-parity`.
-/

@[expose] public section

noncomputable section

open Finset PiTensorProduct
open scoped TensorProduct Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

open CyclicArc ParamExp

variable {N n m : ℕ} [NeZero n] [NeZero m] {G : GaugeGroup N} {κ : Type*} {d : κ → ℕ}

namespace LocalisationField

variable {ι : Type*} [Fintype ι] (H : LocalisationField G n m ι)
  (hG : G.LieInput) (η : ℂ) (U : GField G n) (a : Form1 N n) (B : Form1 N m)
  (π : ∀ c, UnitaryRep G (d c))

/-- The transports of [WL] `lem:tensor-size` over the complex background `exp(iηa)U`. -/
def moveTransportOver (s : ι → ℂ) (c : κ) (b : Bond n) : Matrix (Fin (d c)) (Fin (d c)) ℂ :=
  (π c).bondTransportC hG U [η • H s B, η • a] b

/-- At the real background these are the transports in [WL] `lem:word-expansion`. -/
@[simp] theorem moveTransportOver_zero :
    H.moveTransportOver hG η U 0 B π = H.moveTransport hG η U B π := by
  funext s c b
  simp [moveTransportOver, moveTransport, UnitaryRep.bondTransportC,
    UnitaryRep.linkTransportC, UnitaryRep.linkTransportCInv, List.reverse_cons]

end LocalisationField

variable [Fintype κ] [DecidableEq κ] {γ : κ → List (Bond n)} {Q : Type*} [DecidableEq Q]
  {ints : Q → Finset (Σ c, CyclicArc (γ c).length)} {𝔅 : Finset Q}
  {g : CubeGrid n} {bc : Bond n → Finset g.Idx} {dep : Q → Finset (Site n)}
  {S : Finset g.Idx} (P : (factorGroups (wallGraph (ZMod g.num)) S
    fun a : familyFactors ints 𝔅 ↦ g.familyFactorCubes γ bc dep a).parts)

/-- The cubes of the components touched by the block `P` ([WL] `lem:word-expansion`). -/
def groupCubes : Finset g.Idx :=
  (wallGraph (ZMod g.num)).touchingPart S (P.1.biUnion fun a ↦ g.familyFactorCubes γ bc dep a)

namespace IsArcFamily

variable (h : IsArcFamily ints 𝔅) (H : LocalisationField G n m g.Idx)
  (hG : G.LieInput) (η : ℂ) (U : GField G n) (a : Form1 N n) (π : ∀ c, UnitaryRep G (d c))
  (τ : ∀ c, Matrix (Fin (d c)) (Fin (d c)) ℂ →L[ℂ] ℂ)

/-- A factor of the block together with one of its places ([WL] `lem:tensor-size`). -/
abbrev GroupPlace := Σ j : P.1, ↥(familyFactorPlaces ints 𝔅 j.1)

/-- The fine bond leading at a place of the collapsed word ([WL] `lem:word-expansion`). -/
def groupBond (j : GroupPlace P) : Bond n :=
  (γ j.2.1.1).get (heads (𝔅.biUnion ints) j.2.1.1)[j.2.1.2]

/-- The iterated projective tensor product on the places of `P` ([WL] `lem:tensor-size`). -/
def groupProduct (d : κ → ℕ) :
    ContinuousMultilinearMap ℂ
      (fun j : GroupPlace P ↦ Matrix (Fin (d j.2.1.1)) (Fin (d j.2.1.1)) ℂ)
      (⨂[ℂ] j : P.1, ⨂[ℂ] i : familyFactorPlaces ints 𝔅 j.1,
        Matrix (Fin (d i.1.1)) (Fin (d i.1.1)) ℂ) :=
  (tprodL ℂ).compContinuousMultilinearMap
    (fun j : P.1 ↦ tprodL ℂ (E := fun i : familyFactorPlaces ints 𝔅 j.1 ↦
      Matrix (Fin (d i.1.1)) (Fin (d i.1.1)) ℂ))

/-- The two projective tensor products together are contractive ([WL] `lem:tensor-size`). -/
theorem norm_groupProduct_le (d : κ → ℕ) : ‖groupProduct P d‖ ≤ 1 := by
  unfold groupProduct
  refine (ContinuousMultilinearMap.norm_compContinuousMultilinearMap_le _ _).trans ?_
  refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans (opNorm_tprodL_le ℂ _)
  exact prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun _ _ ↦ opNorm_tprodL_le ℂ _

/-- Before restricting the field, the block product in [WL] `lem:tensor-size` is the
iterated tensor product of the single-bond transports. No insertion enters this block. -/
theorem groupTensor_eq_transportProduct (hf : ∀ j : P.1, j.1.1.isLeft) (B : Form1 N m)
    (Y : (g.Idx → ℂ) → ∀ W : 𝔅, ⨂[ℂ] I : ints W, Matrix (Fin (d I.1.1)) (Fin (d I.1.1)) ℂ) :
    h.groupTensor g bc dep τ (H.moveTransportOver hG η U a B π) Y S P =
      coeff (groupCubes P) (fun s ↦
        transportProduct hG U (fun j : GroupPlace P ↦ π j.2.1.1)
          (groupBond P) (groupProduct P d) η a (H s B)) 0 := by
  unfold groupTensor ParamExp.groupTensor
  congr 2
  funext s
  rw [ContinuousMultilinearMap.PartitionSplitting.ofPiTensorProduct_blockProd]
  unfold transportProduct groupProduct
  rw [ContinuousMultilinearMap.compContinuousMultilinearMap_apply]
  refine congrArg _ (funext fun j ↦ ?_)
  exact h.factorTensor_of_isLeft _ _ (hf j)

/-- **Restriction to the component** in [WL] `lem:tensor-size`, `lem:tensor-parity`.
At a full field in the domain, locality identifies the tensor with its value on the
zero extension of the restricted field `x`. -/
theorem groupTensor_eq_localisationGroupTensor (hf : ∀ j : P.1, j.1.1.isLeft)
    {Δ : Fin 4 → Site n → g.Idx} {Δ' : Fin 4 → Site m → g.Idx}
    (hH : H.IsLocal (wallGraph (ZMod g.num)) Δ Δ') {T : Finset (Fin 4 × Site m)}
    {B : Form1 N m} (hB : ‖B‖ < H.fieldRadius) {x : T → G.lieCSubmodule hG}
    (hx : ‖x‖ < H.fieldRadius)
    (heq : ∀ μ y, Δ' μ y ∈ groupCubes P → B μ y = lieCForm hG T x μ y)
    (Y : (g.Idx → ℂ) → ∀ W : 𝔅, ⨂[ℂ] I : ints W, Matrix (Fin (d I.1.1)) (Fin (d I.1.1)) ℂ) :
    h.groupTensor g bc dep τ (H.moveTransportOver hG η U a B π) Y S P =
      H.groupTensor hG T (groupCubes P)
        (transportProduct hG U (fun j : GroupPlace P ↦ π j.2.1.1)
          (groupBond P) (groupProduct P d) η a) x := by
  rw [h.groupTensor_eq_transportProduct P H hG η U a π τ hf]
  exact hH.coeff_eq_groupTensor H hG T (groupCubes P)
    (analyticAt_transportProduct hG U _ _ _ η a) hB hx heq

/-- For a memberless block each factor contributes exactly one fine bond occurrence
([WL] `lem:tensor-size`). -/
theorem card_groupPlace (hf : ∀ j : P.1, j.1.1.isLeft) :
    Fintype.card (GroupPlace P) = #P.1 := by
  simp only [GroupPlace, Fintype.card_sigma, card_familyFactorPlaces_of_isLeft (hf _)]
  simp

/-- **Length in step units** in [WL] `lem:tensor-size` and `lem:tensor-members`.
Count any set of free factors of a touched block. For the memberless case take all of
`P` and use `card_groupPlace`. -/
theorem groupArcLength_le [Nonempty κ] {s M l u : ℕ} [NeZero l] {e : s * l = n}
    {ℓ : κ → Loop l} {Λ : ℝ} (hγ : IsStepLoops γ s l e ℓ Λ u)
    (hg : g.side = M * s) (hM : 1 ≤ M) (hMu : M + 2 ≤ u)
    (hbc : ∀ b, bc b ⊆ g.bondCubes b) (hσ : (groupCubes P).Nonempty)
    {J : Finset (familyFactors ints 𝔅)} (hJ : J ⊆ P.1) (hf : ∀ j ∈ J, j.1.isLeft) :
    (#J : ℝ) / s ≤ 4 * Λ * M * #(groupCubes P) := by
  let place := fun j : J ↦ j.1.1.getLeft (hf _ j.2)
  have hinj : Function.Injective place := by
    intro i j hij
    apply Subtype.ext
    apply Subtype.ext
    rw [← Sum.inl_getLeft _ (hf _ i.2), ← Sum.inl_getLeft _ (hf _ j.2)]
    exact congrArg Sum.inl hij
  have hcard : #(J.attach.image place) = #J := by
    rw [card_image_of_injective _ hinj, card_attach]
  rw [← hcard]
  apply hγ.arcLength_le hg hM hMu
  intro p hp
  obtain ⟨j, _, rfl⟩ := mem_image.1 hp
  have hj := hJ j.2
  have htouch := hσ.mono (touchingPart_biUnion_subset_of_mem_factorGroups P.2 hj)
  obtain ⟨Δ, hΔ, hb⟩ := not_disjoint_iff.1
    (mt SimpleGraph.touchingPart_eq_empty_iff.2 htouch.ne_empty)
  refine ⟨Δ, SimpleGraph.mem_touchingPart_of_mem hΔ (mem_biUnion.2 ⟨j.1, hj, hb⟩), hbc _ ?_⟩
  rw [← Sum.inl_getLeft _ (hf _ j.2)] at hb
  exact hb

/-- The weight `S_Y` from [WL] `lem:tensor-parity`, before the Schwarz gain. -/
def groupTensorWeight (η : ℂ) (c A k : ℝ) : ℝ :=
  Real.exp (c * A * (‖η‖ * Fintype.card (GroupPlace P))) * Real.exp (-(k - 2) * #(groupCubes P))

variable {T : Finset (Fin 4 × Site m)} {k ε c A : ℝ}
  (hf : ∀ j : P.1, j.1.1.isLeft) (hσ : (groupCubes P).Nonempty)
  (hk : 1 ≤ k) (hR : H.IsTensorRadius k ε) (hc : 0 ≤ c)
  (hπ : ∀ j : GroupPlace P, 2 * (π j.2.1.1).repConst ≤ c)
  (ha : ∀ j, a (groupBond P j).posCoord.1 (groupBond P j).posCoord.2 ∈ G.lieC)
  (hA : ∀ j, ‖a (groupBond P j).posCoord.1 (groupBond P j).posCoord.2‖ ≤ A)
  (hcost : c * (H.normConst * ε) * (‖η‖ * Fintype.card (GroupPlace P)) ≤ #(groupCubes P))

include hf hσ hk hR hc hπ ha hA hcost

/-- **The block bound before Schwarz** ([WL] `lem:tensor-size`, `lem:tensor-parity`).
For a free block the estimates are independent of all insertions. -/
theorem hasTensorBound_groupTensor (T : Finset (Fin 4 × Site m))
    (Y : (g.Idx → ℂ) → ∀ W : 𝔅, ⨂[ℂ] I : ints W, Matrix (Fin (d I.1.1)) (Fin (d I.1.1)) ℂ) :
    HasTensorBound (fun x ↦ h.groupTensor g bc dep τ
      (H.moveTransportOver hG η U a (lieCForm hG T x) π) Y S P) ε
      (groupTensorWeight P η c A k) := by
  simp only [h.groupTensor_eq_transportProduct P H hG η U a π τ hf]
  exact H.hasTensorBound hG T hσ hk hR U (fun j : GroupPlace P ↦ π j.2.1.1)
    (groupBond P) (groupProduct P d) η a (norm_groupProduct_le P d) hc hπ ha hA hcost

/-- **[WL] `eq:tensor-size`** on the closed ball of restricted fields, with
`‖η‖ * card (GroupPlace P)` the arc length in step units. For a full field in the open
domain use `groupTensor_eq_localisationGroupTensor` to pass to the restriction. -/
theorem norm_groupTensor_le {x : T → G.lieCSubmodule hG} (hx : ‖x‖ ≤ ε)
    (Y : (g.Idx → ℂ) → ∀ W : 𝔅, ⨂[ℂ] I : ints W, Matrix (Fin (d I.1.1)) (Fin (d I.1.1)) ℂ) :
    ‖h.groupTensor g bc dep τ (H.moveTransportOver hG η U a (lieCForm hG T x) π) Y S P‖ ≤
      groupTensorWeight P η c A k * (‖x‖ / ε) := by
  exact (h.hasTensorBound_groupTensor P H hG η U a π τ hf hσ hk hR hc hπ ha hA hcost
    T Y).norm_le_mul_div hx

/-- **[WL] `eq:tensor-parity`** for the block evaluated at the two restrictions of
`unitBprime`. The insertions may vary freely, as the block touches no member. -/
theorem norm_groupTensor_parity {α : Type*} [Neg α] {L l : ℕ} [NeZero l] [NeZero (L * l)]
    {r : ℝ} {D : CoordinateSets L l} {F V : Config N (L * l)}
    (hV : IsCoordinateSetting G r D F V) (hr : G.IsLogRadius r) (hL : Odd L) (hl : 2 ≤ l)
    {c₀ ry ϑ : ℝ} (hc₀ : 1 + 2 * L ^ 3 * unitConst r L ≤ c₀) (hb : 2 * c₀ * ry * ϑ ≤ ε / 2)
    {Z : Form1 N (L * l)} (hZ : ‖Z‖ ≤ ry * ϑ) (hs : ‖Z‖ ≤ coordMoveRadius r L)
    (q : T → Fin 4 × Site (L * l)) {B : α → T → G.lieCSubmodule hG} {x : α}
    (hx : ∀ i, (B x i).val = unitBprime r L V D.coarse Z (q i).1 (q i).2)
    (hn : ∀ i, (B (-x) i).val = unitBprime r L V D.coarse (-Z) (q i).1 (q i).2)
    (Y : α → (g.Idx → ℂ) → ∀ W : 𝔅, ⨂[ℂ] I : ints W, Matrix (Fin (d I.1.1)) (Fin (d I.1.1)) ℂ) :
    ‖evenPart (fun z ↦ h.groupTensor g bc dep τ
      (H.moveTransportOver hG η U a (lieCForm hG T (B z)) π) (Y z) S P) x‖ ≤
        tensorEvenConst L (unitConst r L) c₀ ry ε * ϑ ^ 2 *
          groupTensorWeight P η c A k ∧
    ‖oddPart (fun z ↦ h.groupTensor g bc dep τ
      (H.moveTransportOver hG η U a (lieCForm hG T (B z)) π) (Y z) S P) x‖ ≤
        (2 * c₀ * ry / ε * ϑ + tensorEvenConst L (unitConst r L) c₀ ry ε * ϑ ^ 2) *
          groupTensorWeight P η c A k := by
  have bound := h.hasTensorBound_groupTensor P H hG η U a π τ hf hσ hk hR hc hπ ha hA hcost T (Y x)
  simpa only [Function.comp_def, h.groupTensor_eq_transportProduct P H hG η U a π τ hf] using
    hV.norm_parts_comp_unitBprime_le hr hL hl bound hc₀ hb hZ hs q hx hn

end IsArcFamily

end CoreLean.WilsonLoop
