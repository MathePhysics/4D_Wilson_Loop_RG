module

public import CoreLean.WilsonLoop.Core.MarkedPolymerSum
public import CoreLean.WilsonLoop.ForMathlib.Logic.Equiv.Fin
public import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.Module.Multilinear.Comp
public import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.Module.Multilinear.DomDomCongr
public import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.Module.Multilinear.PartitionSplitting

/-!
# The activity of separated parts — `lem:fluctuation-identity`(iii)

The Core's `lem:fluctuation-identity`(iii) (`Continuum Limit Drafts/BALABAN_CORE.tex`): for a
nonempty union `Z ⊇ D^#` of cubes of `π_{n+1}`, `𝖧(Z) = ⊗_C 𝖧_{𝔊(C)}(C)`, the tensor product over
the linked classes `C` of `Z`, "the tensor product of the spaces of all the factors being
identified with the product over the classes of the products over `𝔊(C)`".
`Core/ActivityFactorisation.lean` proves it for two parts
(`IsActivityTermConstants.activity_union_of_separated`).  This file gives it for any finite family
of parts, in the form `𝖧(⋃_k Z_k) = J((𝖧_k(Z_k))_k)`: the marked factors of the part `k` have the
product `f_k`, with values in a space `F_k`, and the product of all the marked factors is
`m = J ∘ (f_k)_k` for a continuous multilinear map `J` of the `F_k`, the Core's identification of
the tensor products.  The product in a commutative algebra `𝔸` is the case `J = Π_k`.

## Main statements

* `IsActivityTermConstants.activity_compContinuousMultilinearMap`: **the activity commutes with
  continuous linear maps** of the product of the marked factors, `𝖧[L ∘ m](Z) = L 𝖧[m](Z)`; the
  case of one part.
* `IsActivityTermConstants.activity_sup_eq_comp`: for parts `Z_k`, `k ∈ B`, pairwise separated
  and nonempty, marks `Σ k, β k` whose sets `D_⟨k, j⟩` lie in `Z_k`, and `m = J ∘ (f_k)_k`,
  `𝖧(⋃_k Z_k) = J((𝖧_k(Z_k))_k)`, `𝖧_k` the activity of the data with the marks of the part `k`
  and the product `f_k`; `activity_sup_eq_comp_fin` for `B = Fin (r + 1)`, the induction.
* `IsActivityTermConstants.activity_sup_eq_comp_marksIn`: the same for a finite set `𝔐` of parts
  and the activities `𝖧_{𝔊(M)}(M)` of the data with the marks `𝔊(M)` in each part `M`
  (`FluctuationData.restrictParamTerm`): `𝖧(⋃ 𝔐) = J((𝖧_{𝔊(M)}(M))_{M ∈ 𝔐})`.
* `IsActivityTermConstants.activity_eq_comp_linkedClasses`: **`lem:fluctuation-identity`(iii)**,
  `𝖧(Z) = J((𝖧_{𝔊(C)}(C))_C)` over the linked classes `C` of `Z ⊇ D^#`.
* `IsActivityTermConstants.activity_sup_eq_prod`, `activity_sup_eq_prod_marksIn`,
  `activity_eq_prod_linkedClasses`: the same for a product `m = Π_k f_k` with values in a complete
  normed commutative `ℂ`-algebra `𝔸`; `activity_sup_eq_prod_mkPiAlgebra` for marked factors with
  values in `𝔸` and their product.
* `IsActivityTermConstants.activity_sup_eq_glueAlong`: for a family `𝔐` of marked polymers
  (`Cubes.IsMarkedFamily`) and a splitting `s` of `m` over the partitions of the marks
  (`ContinuousMultilinearMap.PartitionSplitting`), `𝖧(⋃ 𝔐) = ⊗_{M ∈ 𝔐} 𝖧_{𝔊(M)}(M)`, the tensor
  product being the map `J` of the partition `(𝔊(M))_{M ∈ 𝔐}`.
* `IsFluctuationIdentitySetting.integral_eq_sum_markedPairs_glueAlong`:
  **`eq:marked-polymer-sum`**, `𝖨 = Σ_{(𝔐, 𝒵)} (Π_{Z ∈ 𝒵} 𝖧_∅(Z)) ⊗_{M ∈ 𝔐} 𝖧_{𝔊(M)}(M)`, with or
  without marks; `IsFluctuationIdentitySetting.integral_eq_sum_xim_smul_glueAlong`: the first
  display of the proof of `lem:marked-expansion`, `𝖨 = Σ_𝔐 Ξ(𝔐) ⊗_{M ∈ 𝔐} 𝖧_{𝔊(M)}(M)`.
* `IsFluctuationIdentitySetting.integral_eq_sum_markedPairs_prod`,
  `IsFluctuationIdentitySetting.integral_eq_sum_xim_smul_prod`: the same with the product
  `Π_{M ∈ 𝔐}` of a commutative algebra `𝔸`, for marked factors with values in `𝔸` and their
  product, the splitting `ContinuousMultilinearMap.PartitionSplitting.mkPiAlgebra`.

## Implementation notes

* **The induction.**  The parts are indexed by `Fin (r + 1)` and the marks by `Σ i, β i`; the
  first part and the others are split off by `Equiv.sigmaFinSucc`, and the binary factorisation
  applies with `J₂ (y, L) = L y` (`ContinuousLinearMap.apply`): the marked factors of the first part
  have the product `f_0`, those of the others the product
  `(J curried in its first variable) ∘ (f_{i+1})ᵢ`, with values in `F_0 →L E'`
  (`ContinuousMultilinearMap.curryLeft`, `ContinuousLinearMap.flipMultilinear`).  For one part, `J`
  is a continuous linear map of `F_0`, and the activity commutes with it.  Any finite index type of
  parts is reduced to `Fin (r + 1)` (`ContinuousMultilinearMap.domDomCongr'`), and the parts
  `M ∈ 𝔐` with their marks `𝔊(M)` to the sigma type `Σ M : 𝔐, 𝔊(M)`, by relabelling the marks
  (`FluctuationData.paramTerm_comapMarks`).
* **The tensor product.**  The Core's `⊗` is any continuous multilinear `J`: the activities of the
  parts take values in the spaces `F_k` of the products of their marked factors, and `J` is the
  identification of the tensor product of these with the space of the product of all the marked
  factors.
* **The two forms of the product of the marked factors.**  For marks `Σ k, β k` indexed by the
  parts, the product is given as `m = J ∘ (f_k)_k` (`activity_sup_eq_comp`), so that the setting
  of `lem:activity-term` is a hypothesis on `J ∘ (f_k)_k` itself.  For a set `𝔐` of parts, or
  the linked classes, the marks `𝔊` are not a sigma type and the sets `𝔊(M)` are read off the
  geometry, so `m` is any product of the marked factors with `m x = J((f_M(x|𝔊(M)))_M)`
  (`activity_sup_eq_comp_marksIn`, `activity_eq_comp_linkedClasses`).
* **The tensor product over a family of marked polymers.**  In `eq:marked-polymer-sum` the family
  `𝔐`, and with it the partition `(𝔊(M))_{M ∈ 𝔐}` of the marks, runs over a sum, so the
  identification `J` of the tensor products is needed for every partition at once: it is a
  splitting of `m` over the partitions of the marks (`ContinuousMultilinearMap.PartitionSplitting`:
  products `f_S` of the marked factors of every set `S` of marks, and a map `J_𝔓` for every
  partition `𝔓` with `m x = J_𝔓((f_S(x|S))_{S ∈ 𝔓})`), and the term of `𝔐` is
  `glueAlong 𝔊(·) 𝔐`, the map `J` of the partition into the sets `𝔊(M)` with its variables
  indexed by the members of `𝔐`.  That the sets `𝔊(M)` are an indexed partition of the marks
  (Mathlib's `IndexedPartition`) is `Cubes.IsMarkedFamily.indexedPartition`.
* **Parts without marks** are allowed: their factor `f_k` is a continuous multilinear map of no
  variables, a constant.  The blocks of parts are indexed by a type in `Type`, as the sets `𝔐` of
  unions of cubes are.

## References

* Core, `lem:fluctuation-identity`(iii) and its proof, (iv), `eq:marked-polymer-sum`.
-/

@[expose] public section

open Finset SimpleGraph

noncomputable section

universe u

namespace CoreLean.WilsonLoop

/-! ### The marks of disjoint parts -/

namespace Cubes

variable {m : ℕ} {𝔊 : Type*} [Fintype 𝔊] {D : 𝔊 → Finset (Fin 4 → ZMod m)}
  {𝔐 : Finset (Finset (Fin 4 → ZMod m))}

/-- **The sets of marks of disjoint unions of cubes are disjoint**, the sets `D_G` being
nonempty: `𝔊(M) ∩ 𝔊(M') = ∅` for disjoint `M`, `M'`. -/
theorem pairwiseDisjoint_marksIn (h𝔐 : (𝔐 : Set (Finset (Fin 4 → ZMod m))).PairwiseDisjoint id)
    (hne : ∀ x, (D x).Nonempty) :
    (𝔐 : Set (Finset (Fin 4 → ZMod m))).PairwiseDisjoint (marksIn D) := fun _ hM _ hM' h ↦
  disjoint_left.2 fun x hx hx' ↦ by
    obtain ⟨a, ha⟩ := hne x
    exact disjoint_left.1 (h𝔐 hM hM' h) (mem_marksIn.1 hx ha) (mem_marksIn.1 hx' ha)

/-- **A product over the marks is the product over the parts of the products over their marks**:
if every set `D_G` is nonempty and lies in one of the pairwise disjoint unions `M ∈ 𝔐` of cubes,
`Π_G v_G = Π_{M ∈ 𝔐} Π_{G ∈ 𝔊(M)} v_G`. -/
theorem prod_eq_prod_marksIn {α : Type*} [CommMonoid α]
    (h𝔐 : (𝔐 : Set (Finset (Fin 4 → ZMod m))).PairwiseDisjoint id) (hne : ∀ x, (D x).Nonempty)
    (hD : ∀ x, ∃ M ∈ 𝔐, D x ⊆ M) (v : 𝔊 → α) :
    ∏ x, v x = ∏ M ∈ 𝔐, ∏ x ∈ marksIn D M, v x := by
  classical
  rw [← prod_biUnion (pairwiseDisjoint_marksIn h𝔐 hne)]
  refine (prod_subset (subset_univ _) fun x _ hx ↦ (hx ?_).elim).symm
  obtain ⟨M, hM, hxM⟩ := hD x
  exact mem_biUnion.2 ⟨M, hM, mem_marksIn.2 hxM⟩

/-- The set `𝔊(M)` of the marks of a member of a family of marked polymers is nonempty. -/
theorem IsMarkedFamily.marksIn_nonempty (h𝔐 : IsMarkedFamily D 𝔐) {M : Finset (Fin 4 → ZMod m)}
    (hM : M ∈ 𝔐) : (marksIn D M).Nonempty :=
  marksIn_nonempty_iff.2 (h𝔐.isMarkedPolymer M hM).2

/-- **The sets `𝔊(M)` of the marks of a family of marked polymers are an indexed partition of
the marks** (`IndexedPartition`, Core `eq:marked-polymer-sum`: "whose sets `𝔊(M)` form a partition
of `𝔊`"), indexed by the members of the family. -/
noncomputable def IsMarkedFamily.indexedPartition (h𝔐 : IsMarkedFamily D 𝔐) :
    IndexedPartition fun M : 𝔐 ↦ (marksIn D M : Set 𝔊) :=
  .mk' _ (fun M M' hMM' ↦ Set.disjoint_left.2 fun x hx hx' ↦ hMM' <| Subtype.ext <|
      (h𝔐.existsUnique_mem_marksIn x).unique ⟨M.2, hx⟩ ⟨M'.2, hx'⟩)
    (fun M ↦ coe_nonempty.2 (h𝔐.marksIn_nonempty M.2)) fun x ↦
    let ⟨M, ⟨hM, hx⟩, _⟩ := h𝔐.existsUnique_mem_marksIn x
    ⟨⟨M, hM⟩, hx⟩

/-- **The tensor product over a family of marked polymers in a commutative algebra is the
product**: for the splitting of the product `Π_G` of a commutative normed algebra `A` into the
products over the parts (`ContinuousMultilinearMap.PartitionSplitting.mkPiAlgebra`), `J` of the
partition `(𝔊(M))_{M ∈ 𝔐}` is `Π_{M ∈ 𝔐}`. -/
theorem IsMarkedFamily.mkPiAlgebra_glueAlong (𝕜 : Type*) {A : Type*} [NontriviallyNormedField 𝕜]
    [NormedCommRing A] [NormedAlgebra 𝕜 A] [DecidableEq 𝔊] (h𝔐 : IsMarkedFamily D 𝔐)
    (y : Finset (Fin 4 → ZMod m) → A) :
    (ContinuousMultilinearMap.PartitionSplitting.mkPiAlgebra 𝕜 𝔊 A).glueAlong (marksIn D) 𝔐
      (fun M ↦ y M) = ∏ M ∈ 𝔐, y M := by
  rw [ContinuousMultilinearMap.PartitionSplitting.mkPiAlgebra_glueAlong_apply h𝔐.indexedPartition]
  exact prod_coe_sort 𝔐 y

end Cubes

namespace IsActivityTermConstants

variable {F W : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] [NormedAddCommGroup W] [NormedSpace ℂ W]
  {c : FibrePairing F W} {γf CB cA CA : ℝ}
  {T ι P E' 𝔸 : Type u} [Fintype T] [DecidableEq T] [Fintype ι] [NormedAddCommGroup P]
  [NormedSpace ℂ P] [NormedAddCommGroup E'] [NormedSpace ℂ E'] [CompleteSpace E']
  [NormedCommRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸]
  {n : ℕ} [NeZero n] {g G : CubeGrid n} {ν : Seminorm ℝ F} {𝓛 : Set P}
  {κ E₀ εV t κ₁ δI M Xsup : ℝ} {O : P → Finset g.Idx → (G.Idx → ℂ) → ConditioningOperators T W}
  {l : P}

/-! ### One part: continuous linear maps of the marked factors -/

section ContinuousLinearMap

variable {𝔊 E'' : Type u} [Fintype 𝔊] {E : 𝔊 → Type u} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, NormedSpace ℂ (E x)] [∀ x, FiniteDimensional ℂ (E x)] [∀ x, MeasurableSpace (E x)]
  [∀ x, BorelSpace (E x)] [NormedAddCommGroup E''] [NormedSpace ℂ E''] [CompleteSpace E'']
  {K : FluctuationGeometry T ι 𝔊 g.Idx} {D : FluctuationData T F P ι 𝔊 E}
  {m : ContinuousMultilinearMap ℂ E E'}

/-- **`f(Z₀; s)` commutes with continuous linear maps of the product of the marked factors** (Core,
`lem:fluctuation-identity`(iii), the identification of the spaces of the factors): in the setting
of `lem:activity-term`, on the polydisc of `lem:activity-term`, `f(Z₀; s)` with `L ∘ m` is `L` of
`f(Z₀; s)` with `m`. -/
theorem paramTerm_compContinuousMultilinearMap (hc : IsActivityTermConstants.{u} c γf CB cA CA)
    (hS : IsActivitySetting K D m ν 𝓛 κ E₀ εV t κ₁ δI M Xsup cA CA) {Z₀ : Finset g.Idx}
    (hZ₀ : Z₀.Nonempty) {σ : Finset G.Idx} (hσ : Disjoint σ (CubeGrid.activityCentre g G Z₀))
    (hO : IsActivityOperators c K O Z₀ σ κ₁ 𝓛 γf (cA / M ^ 4) CB) {s : G.Idx → ℂ}
    (hp : (s, l) ∈ CubeGrid.activityDomain g G Z₀ σ κ₁ 𝓛) (L : E' →L[ℂ] E'') :
    D.paramTerm K (L.compContinuousMultilinearMap m) c O l 0 Z₀ s =
      L (D.paramTerm K m c O l 0 Z₀ s) :=
  D.paramTerm_compContinuousMultilinearMap K m c O L
    (hc.isCondIntegrable_resummedTerm hS hZ₀ hσ hO hp)

/-- **`𝖧(Z)` commutes with continuous linear maps of the product of the marked factors** (Core,
`lem:fluctuation-identity`(iii) for one class, where the tensor product of the spaces of the
factors is identified with the space of their product): in the setting of `lem:activity-term`,
with the background bounds of the operators, `𝖧(Z)` with `L ∘ m` is `L` of `𝖧(Z)` with `m`. -/
theorem activity_compContinuousMultilinearMap (hc : IsActivityTermConstants.{u} c γf CB cA CA)
    (hS : IsActivitySetting K D m ν 𝓛 κ E₀ εV t κ₁ δI M Xsup cA CA)
    (hO : IsBackgroundActivityOperators c K O κ₁ 𝓛 γf (cA / M ^ 4) CB) (hl : l ∈ 𝓛)
    (L : E' →L[ℂ] E'') (Z : Finset G.Idx) :
    activity g G (D.paramTerm K (L.compContinuousMultilinearMap m) c O l 0) Z =
      L (activity g G (D.paramTerm K m c O l 0) Z) := by
  have ha := fun Z₀ (hZ₀ : Z₀.Nonempty) ↦ hc.analyticOnNhd_paramTerm hS hZ₀ (hO Z₀ hZ₀) hl
  rw [← activity_comp_comm L fun Z₀ hZ₀ ↦ ha Z₀ hZ₀.nonempty _]
  refine activity_congr_of_eqOn (fun Z₀ hZ₀ ↦ hc.analyticOnNhd_paramTerm
      (hS.compContinuousMultilinearMap L) hZ₀.nonempty (hO Z₀ hZ₀.nonempty) hl _)
    (fun Z₀ hZ₀ ↦ (L.analyticOnNhd Set.univ).comp (ha Z₀ hZ₀.nonempty _) (Set.mapsTo_univ _ _))
    fun Z₀ hZ₀ s hs ↦ ?_
  exact hc.paramTerm_compContinuousMultilinearMap hS hZ₀.nonempty disjoint_compl_left
    (hO Z₀ hZ₀.nonempty) (CubeGrid.mk_mem_activityDomain_compl_of_norm_le_one hS.one_lt_exp
      (CoreLean.ParamExp.norm_apply_le_one_of_mem_unitBox_zero hs) hl) L

end ContinuousLinearMap

/-! ### Parts indexed by `Fin (r + 1)` -/

/-- **`𝖧(⋃_i Z_i) = J((𝖧_i(Z_i))_i)` for parts indexed by `Fin (r + 1)`** (Core,
`lem:fluctuation-identity`(iii)), the induction behind `activity_sup_eq_comp`, under its
hypotheses. -/
theorem activity_sup_eq_comp_fin (hc : IsActivityTermConstants.{u} c γf CB cA CA) (hγ : 0 < γf)
    (hg : g.side ∣ G.side) {r : ℕ} {β : Fin (r + 1) → Type u} [∀ i, Fintype (β i)]
    {E : (Σ i, β i) → Type u} [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℂ (E x)]
    [∀ x, FiniteDimensional ℂ (E x)] [∀ x, MeasurableSpace (E x)] [∀ x, BorelSpace (E x)]
    {Fk : Fin (r + 1) → Type u} [∀ i, NormedAddCommGroup (Fk i)] [∀ i, NormedSpace ℂ (Fk i)]
    [∀ i, CompleteSpace (Fk i)] {K : FluctuationGeometry T ι (Σ i, β i) g.Idx}
    {D : FluctuationData T F P ι (Σ i, β i) E} {J : ContinuousMultilinearMap ℂ Fk E'}
    {f : ∀ i, ContinuousMultilinearMap ℂ (fun j : β i ↦ E ⟨i, j⟩) (Fk i)}
    (hS : IsActivitySetting K D (J.compContinuousMultilinearMap f) ν 𝓛 κ E₀ εV t κ₁ δI M Xsup cA
      CA)
    (hK : K.IsProper) (hKc : K.IsConnected)
    (hO : IsBackgroundActivityOperators c K O κ₁ 𝓛 γf (cA / M ^ 4) CB)
    (hcl : IsClassLocal g G K c (O l)) (hl : l ∈ 𝓛) {Z : Fin (r + 1) → Finset G.Idx}
    (hZ : Pairwise fun i j ↦ (wallGraph (ZMod G.num)).Separated (Z i : Set G.Idx) (Z j))
    (hZne : ∀ i, (Z i).Nonempty) (hD : ∀ x, K.markedCover g G x ⊆ Z x.1) :
    activity g G (D.paramTerm K (J.compContinuousMultilinearMap f) c O l 0) (univ.sup Z) =
      J fun i ↦ activity g G
        ((D.comapMarks (Sigma.mk i)).paramTerm (K.comapMarks (Sigma.mk i)) (f i) c O l 0)
          (Z i) := by
  induction r generalizing Xsup E' with
  | zero =>
    -- one part: `J` is a continuous linear map `L` of `F_0`
    let L : Fk 0 →L[ℂ] E' :=
      (ContinuousMultilinearMap.apply ℂ (fun i : Fin 0 ↦ Fk i.succ) E' isEmptyElim).comp J.curryLeft
    have hL : ∀ y : ∀ i, Fk i, L (y 0) = J y := fun y ↦ by
      simp only [L, ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.apply_apply,
        ContinuousMultilinearMap.curryLeft_apply]
      rw [← Fin.cons_self_tail y]
      exact congrArg _ (congrArg _ (funext fun i ↦ i.elim0))
    have hτ : Function.Surjective (Sigma.mk 0 : β 0 → Σ i, β i) := by
      rintro ⟨i, b⟩
      obtain rfl : i = 0 := Fin.subsingleton_one.elim i 0
      exact ⟨b, rfl⟩
    obtain ⟨_, hS₀⟩ := hS.exists_comapMarks (Sigma.mk 0) (f 0)
    rw [show (univ : Finset (Fin (0 + 1))) = {0} from univ_unique (α := Fin 1), sup_singleton,
      ← FluctuationData.paramTerm_comapMarks (D := D) (K := K)
        (m := J.compContinuousMultilinearMap f) (m' := L.compContinuousMultilinearMap (f 0)) hτ
        (fun l A ↦ hL fun i ↦ f i fun j ↦ D.marked ⟨i, j⟩ l A) c O l 0,
      hc.activity_compContinuousMultilinearMap hS₀ hO hl L]
    exact hL fun i ↦ activity g G
      ((D.comapMarks (Sigma.mk i)).paramTerm (K.comapMarks (Sigma.mk i)) (f i) c O l 0) (Z i)
  | succ r ih =>
    -- the first part, and the others with `J` curried in its first variable
    let e := (Equiv.sigmaFinSucc β).symm
    let m₂ := J.curryLeft.flipMultilinear.compContinuousMultilinearMap fun i ↦ f i.succ
    obtain ⟨_, hS₂⟩ := hS.exists_comapMarks (e ∘ Sum.inr) m₂
    have hsup : univ.sup Z = Z 0 ∪ univ.sup fun i : Fin (r + 1) ↦ Z i.succ := by
      rw [Fin.univ_succ, sup_cons, sup_map]
      rfl
    have hle : ∀ i : Fin (r + 1), Z i.succ ⊆ univ.sup fun i : Fin (r + 1) ↦ Z i.succ :=
      fun i ↦ le_sup (f := fun i : Fin (r + 1) ↦ Z i.succ) (mem_univ i)
    have h := hc.activity_union_of_separated (e := e) (m₁ := f 0) (m₂ := m₂)
      (J := ContinuousLinearMap.apply ℂ E') hγ hS hg hK hKc (fun a ha b hb ↦ ?_) (hZne 0)
      ((hZne _).mono (hle 0)) (fun j ↦ hD ⟨0, j⟩) (fun x ↦ (hD _).trans (hle x.1))
      (fun x ↦ ?_) hO hcl hl
    · rw [hsup, h]
      refine (congrArg (ContinuousLinearMap.apply ℂ E' _) (ih (hS := hS₂) (hK := hK.comapMarks _)
        (hKc := hKc.comapMarks _) (hO := hO) (hcl := hcl.comapMarks _) (Z := fun i ↦ Z i.succ)
        (fun i j hij ↦ hZ ((Fin.succ_injective _).ne hij)) (fun i ↦ hZne _)
        fun x ↦ hD _)).trans ?_
      exact congrArg J (Fin.cons_self_tail fun i ↦ activity g G
        ((D.comapMarks (Sigma.mk i)).paramTerm (K.comapMarks (Sigma.mk i)) (f i) c O l 0) (Z i))
    · obtain ⟨i, -, hb⟩ := mem_sup.1 hb
      exact hZ (Fin.succ_ne_zero i).symm a ha b hb
    · exact congrArg J (Fin.cons_self_tail fun i ↦ f i fun j ↦ x ⟨i, j⟩).symm

/-! ### Parts indexed by a finite type -/

/-- **`𝖧(⋃_k Z_k) = J((𝖧_k(Z_k))_k)`** (Core, `lem:fluctuation-identity`(iii): "`𝖧(Z) = ⊗_C
𝖧_{𝔊(C)}(C)`, the tensor product of the spaces of all the factors being identified with the
product over the classes of the products over `𝔊(C)`"): for nonempty parts `Z_k`, `k ∈ B`, of
cubes of `π_{n+1}`, pairwise sharing no cube and no wall, marks `Σ k, β k` whose sets `D_⟨k, j⟩`
lie in `Z_k`, products `f_k` of the marked factors of each part with values in complete spaces
`F_k`, and the product `m = J ∘ (f_k)_k` of all the marked factors for a continuous multilinear
`J` of the `F_k`, the activity of the union of the parts is `J` of the activities `𝖧_k(Z_k)` of the
data and the geometry with the marks `β k` of the part and the product `f_k` of their marked
factors.

The hypotheses are those of `activity_union_of_separated`: the setting of `lem:activity-term`, a
positive `γ_f`, nested grids, a proper and connected geometry and the operator obligation
`IsClassLocal`. -/
theorem activity_sup_eq_comp (hc : IsActivityTermConstants.{u} c γf CB cA CA) (hγ : 0 < γf)
    (hg : g.side ∣ G.side) {B : Type} [Fintype B] [Nonempty B] {β : B → Type u}
    [∀ k, Fintype (β k)] {E : (Σ k, β k) → Type u} [∀ x, NormedAddCommGroup (E x)]
    [∀ x, NormedSpace ℂ (E x)] [∀ x, FiniteDimensional ℂ (E x)] [∀ x, MeasurableSpace (E x)]
    [∀ x, BorelSpace (E x)] {Fk : B → Type u} [∀ k, NormedAddCommGroup (Fk k)]
    [∀ k, NormedSpace ℂ (Fk k)] [∀ k, CompleteSpace (Fk k)]
    {K : FluctuationGeometry T ι (Σ k, β k) g.Idx} {D : FluctuationData T F P ι (Σ k, β k) E}
    {J : ContinuousMultilinearMap ℂ Fk E'}
    {f : ∀ k, ContinuousMultilinearMap ℂ (fun j : β k ↦ E ⟨k, j⟩) (Fk k)}
    (hS : IsActivitySetting K D (J.compContinuousMultilinearMap f) ν 𝓛 κ E₀ εV t κ₁ δI M Xsup cA
      CA)
    (hK : K.IsProper) (hKc : K.IsConnected)
    (hO : IsBackgroundActivityOperators c K O κ₁ 𝓛 γf (cA / M ^ 4) CB)
    (hcl : IsClassLocal g G K c (O l)) (hl : l ∈ 𝓛) {Z : B → Finset G.Idx}
    (hZ : Pairwise fun k k' ↦ (wallGraph (ZMod G.num)).Separated (Z k : Set G.Idx) (Z k'))
    (hZne : ∀ k, (Z k).Nonempty) (hD : ∀ x, K.markedCover g G x ⊆ Z x.1) :
    activity g G (D.paramTerm K (J.compContinuousMultilinearMap f) c O l 0) (univ.sup Z) =
      J fun k ↦ activity g G
        ((D.comapMarks (Sigma.mk k)).paramTerm (K.comapMarks (Sigma.mk k)) (f k) c O l 0)
          (Z k) := by
  -- number the parts
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_one_of_ne_zero (Fintype.card_ne_zero (α := B))
  let σ : Fin (r + 1) ≃ B := (Fintype.equivFinOfCardEq hr).symm
  let τ : (Σ i : Fin (r + 1), β (σ i)) → Σ k, β k := fun x ↦ ⟨σ x.1, x.2⟩
  have hτ : Function.Surjective τ := by
    rintro ⟨k, b⟩
    obtain ⟨i, rfl⟩ := σ.surjective k
    exact ⟨⟨i, b⟩, rfl⟩
  let m' := (J.domDomCongr' σ.symm).compContinuousMultilinearMap fun i ↦ f (σ i)
  have hm' : ∀ l A, (m' fun x ↦ D.marked (τ x) l A) =
      J.compContinuousMultilinearMap f fun x ↦ D.marked x l A := fun l A ↦
    J.domDomCongr'_apply_comp_symm σ.symm fun k ↦ f k fun j ↦ D.marked ⟨k, j⟩ l A
  obtain ⟨_, hS'⟩ := hS.exists_comapMarks τ m'
  have h := hc.activity_sup_eq_comp_fin hγ hg hS' (hK.comapMarks τ) (hKc.comapMarks τ) hO
    (hcl.comapMarks τ) hl (Z := Z ∘ σ) (fun i j hij ↦ hZ (σ.injective.ne hij)) (fun i ↦ hZne _)
    fun x ↦ hD _
  have hsup : univ.sup (Z ∘ σ) = univ.sup Z := by
    rw [← map_univ_equiv σ, sup_map]
    rfl
  rw [FluctuationData.paramTerm_comapMarks hτ hm', hsup] at h
  rw [h]
  exact J.domDomCongr'_apply_comp_symm σ.symm fun k ↦ activity g G
    ((D.comapMarks (Sigma.mk k)).paramTerm (K.comapMarks (Sigma.mk k)) (f k) c O l 0) (Z k)

/-- **`𝖧(⋃_k Z_k) = Π_k 𝖧_k(Z_k)`** (Core, `lem:fluctuation-identity`(iii)) for marked factors
with values in any finite-dimensional spaces whose product `m` takes values in a complete normed
commutative `ℂ`-algebra `𝔸` and factorises over the parts, `m x = Π_k f_k(x_k)`:
`activity_sup_eq_comp` for the product `J = Π_k` of `𝔸`. -/
theorem activity_sup_eq_prod (hc : IsActivityTermConstants.{u} c γf CB cA CA) (hγ : 0 < γf)
    (hg : g.side ∣ G.side) {B : Type} [Fintype B] [Nonempty B] {β : B → Type u}
    [∀ k, Fintype (β k)] {E : (Σ k, β k) → Type u} [∀ x, NormedAddCommGroup (E x)]
    [∀ x, NormedSpace ℂ (E x)] [∀ x, FiniteDimensional ℂ (E x)] [∀ x, MeasurableSpace (E x)]
    [∀ x, BorelSpace (E x)] {K : FluctuationGeometry T ι (Σ k, β k) g.Idx}
    {D : FluctuationData T F P ι (Σ k, β k) E} {m : ContinuousMultilinearMap ℂ E 𝔸}
    (hS : IsActivitySetting K D m ν 𝓛 κ E₀ εV t κ₁ δI M Xsup cA CA) (hK : K.IsProper)
    (hKc : K.IsConnected) (hO : IsBackgroundActivityOperators c K O κ₁ 𝓛 γf (cA / M ^ 4) CB)
    (hcl : IsClassLocal g G K c (O l)) (hl : l ∈ 𝓛) {Z : B → Finset G.Idx}
    (hZ : Pairwise fun k k' ↦ (wallGraph (ZMod G.num)).Separated (Z k : Set G.Idx) (Z k'))
    (hZne : ∀ k, (Z k).Nonempty) (hD : ∀ x, K.markedCover g G x ⊆ Z x.1)
    (f : ∀ k, ContinuousMultilinearMap ℂ (fun j : β k ↦ E ⟨k, j⟩) 𝔸)
    (hm : ∀ x, m x = ∏ k, f k fun j ↦ x ⟨k, j⟩) :
    activity g G (D.paramTerm K m c O l 0) (univ.sup Z) =
      ∏ k, activity g G
        ((D.comapMarks (Sigma.mk k)).paramTerm (K.comapMarks (Sigma.mk k)) (f k) c O l 0)
          (Z k) := by
  obtain rfl : m = (ContinuousMultilinearMap.mkPiAlgebra ℂ B 𝔸).compContinuousMultilinearMap f :=
    ContinuousMultilinearMap.ext fun x ↦ (hm x).trans
      (ContinuousMultilinearMap.mkPiAlgebra_apply ℂ B 𝔸 _).symm
  exact (hc.activity_sup_eq_comp hγ hg hS hK hKc hO hcl hl hZ hZne hD).trans
    (ContinuousMultilinearMap.mkPiAlgebra_apply ℂ B 𝔸 _)

/-! ### Parts with their marks: `lem:fluctuation-identity`(iii) -/

section Marks

variable {𝔊 : Type u} [Fintype 𝔊] {E : 𝔊 → Type u} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, NormedSpace ℂ (E x)] [∀ x, FiniteDimensional ℂ (E x)] [∀ x, MeasurableSpace (E x)]
  [∀ x, BorelSpace (E x)] {K : FluctuationGeometry T ι 𝔊 g.Idx} {D : FluctuationData T F P ι 𝔊 E}

/-- **`𝖧(⋃ 𝔐) = J((𝖧_{𝔊(M)}(M))_{M ∈ 𝔐})`** (Core, `lem:fluctuation-identity`(iii)): for a
nonempty finite set `𝔐` of nonempty unions of cubes of `π_{n+1}` which pairwise share no cube and
no wall, such that every set `D_G` lies in a member of `𝔐`, products `f_M` of the marked factors
of the sets `𝔊(M)` of the marks `G` with `D_G ⊆ M`, with values in complete spaces `F_M`, and a
product `m x = J((f_M(x|𝔊(M)))_M)` of all the marked factors for a continuous multilinear `J` of
the `F_M`, the activity of the union of the members of `𝔐` is `J` of the activities
`𝖧_{𝔊(M)}(M)` (`FluctuationData.restrictParamTerm`) of the data and the geometry with the marks of
`𝔊(M)` and the product `f_M` of their marked factors, under the hypotheses of
`activity_union_of_separated`. -/
theorem activity_sup_eq_comp_marksIn (hc : IsActivityTermConstants.{u} c γf CB cA CA)
    (hγ : 0 < γf) (hg : g.side ∣ G.side) {m : ContinuousMultilinearMap ℂ E E'}
    (hS : IsActivitySetting K D m ν 𝓛 κ E₀ εV t κ₁ δI M Xsup cA CA) (hK : K.IsProper)
    (hKc : K.IsConnected) (hO : IsBackgroundActivityOperators c K O κ₁ 𝓛 γf (cA / M ^ 4) CB)
    (hcl : IsClassLocal g G K c (O l)) (hl : l ∈ 𝓛) {𝔐 : Finset (Finset G.Idx)}
    (h𝔐 : (𝔐 : Set (Finset G.Idx)).Pairwise fun M M' ↦
      (wallGraph (ZMod G.num)).Separated (M : Set G.Idx) M')
    (hne : 𝔐.Nonempty) (hM : ∀ M ∈ 𝔐, M.Nonempty) (hD : ∀ x, ∃ M ∈ 𝔐, K.markedCover g G x ⊆ M)
    {Fk : 𝔐 → Type u} [∀ M, NormedAddCommGroup (Fk M)] [∀ M, NormedSpace ℂ (Fk M)]
    [∀ M, CompleteSpace (Fk M)] (J : ContinuousMultilinearMap ℂ Fk E')
    (f : ∀ M : 𝔐, ContinuousMultilinearMap ℂ (fun x : Cubes.marksIn (K.markedCover g G) M ↦ E x)
      (Fk M))
    (hm : ∀ x, m x = J fun M ↦ f M fun i ↦ x i) :
    activity g G (D.paramTerm K m c O l 0) (𝔐.sup id) =
      J fun M ↦ activity g G
        (D.restrictParamTerm K (Cubes.marksIn (K.markedCover g G) M) (f M) c O l 0) M := by
  -- the marks as the sigma type `Σ M : 𝔐, 𝔊(M)`
  have := hne.coe_sort
  let τ : (Σ M : 𝔐, Cubes.marksIn (K.markedCover g G) M.1) → 𝔊 := fun x ↦ x.2.1
  have hτ : Function.Surjective τ := fun x ↦
    let ⟨M, hM, hx⟩ := hD x
    ⟨⟨⟨M, hM⟩, ⟨x, Cubes.mem_marksIn.2 hx⟩⟩, rfl⟩
  have hm' : ∀ l A, (J.compContinuousMultilinearMap f fun x ↦ D.marked (τ x) l A) =
      m fun G ↦ D.marked G l A := fun l A ↦ (hm fun G ↦ D.marked G l A).symm
  obtain ⟨_, hS'⟩ := hS.exists_comapMarks τ (J.compContinuousMultilinearMap f)
  have h := hc.activity_sup_eq_comp hγ hg hS' (hK.comapMarks τ) (hKc.comapMarks τ) hO
    (hcl.comapMarks τ) hl (Z := fun M : 𝔐 ↦ M.1)
    (fun M M' h ↦ h𝔐 M.2 M'.2 (Subtype.coe_injective.ne h)) (fun M ↦ hM M.1 M.2)
    fun x ↦ (Cubes.mem_marksIn (D := K.markedCover g G)).1 x.2.2
  have hsup : (univ.sup fun M : 𝔐 ↦ M.1) = 𝔐.sup id := sup_attach 𝔐 id
  rw [FluctuationData.paramTerm_comapMarks hτ hm', hsup] at h
  exact h

/-- **`𝖧(⋃ 𝔐) = Π_{M ∈ 𝔐} 𝖧_{𝔊(M)}(M)`** (Core, `lem:fluctuation-identity`(iii)), for marked
factors with values in any finite-dimensional spaces whose product `m` takes values in a complete
normed commutative `ℂ`-algebra `𝔸` and factorises over the parts,
`m x = Π_{M ∈ 𝔐} f_M(x|𝔊(M))`: `activity_sup_eq_comp_marksIn` for the product `J = Π_M` of
`𝔸`. -/
theorem activity_sup_eq_prod_marksIn (hc : IsActivityTermConstants.{u} c γf CB cA CA)
    (hγ : 0 < γf) (hg : g.side ∣ G.side) {m : ContinuousMultilinearMap ℂ E 𝔸}
    (hS : IsActivitySetting K D m ν 𝓛 κ E₀ εV t κ₁ δI M Xsup cA CA) (hK : K.IsProper)
    (hKc : K.IsConnected) (hO : IsBackgroundActivityOperators c K O κ₁ 𝓛 γf (cA / M ^ 4) CB)
    (hcl : IsClassLocal g G K c (O l)) (hl : l ∈ 𝓛) {𝔐 : Finset (Finset G.Idx)}
    (h𝔐 : (𝔐 : Set (Finset G.Idx)).Pairwise fun M M' ↦
      (wallGraph (ZMod G.num)).Separated (M : Set G.Idx) M')
    (hne : 𝔐.Nonempty) (hM : ∀ M ∈ 𝔐, M.Nonempty) (hD : ∀ x, ∃ M ∈ 𝔐, K.markedCover g G x ⊆ M)
    (f : ∀ M, ContinuousMultilinearMap ℂ (fun x : Cubes.marksIn (K.markedCover g G) M ↦ E x) 𝔸)
    (hm : ∀ x, m x = ∏ M ∈ 𝔐, f M fun i ↦ x i) :
    activity g G (D.paramTerm K m c O l 0) (𝔐.sup id) =
      ∏ M ∈ 𝔐, activity g G
        (D.restrictParamTerm K (Cubes.marksIn (K.markedCover g G) M) (f M) c O l 0) M := by
  rw [hc.activity_sup_eq_comp_marksIn hγ hg hS hK hKc hO hcl hl h𝔐 hne hM hD
      (ContinuousMultilinearMap.mkPiAlgebra ℂ 𝔐 𝔸) (fun M ↦ f M) fun x ↦ by
        rw [hm, ContinuousMultilinearMap.mkPiAlgebra_apply]
        exact (prod_coe_sort 𝔐 fun M ↦ f M fun i ↦ x i).symm,
    ContinuousMultilinearMap.mkPiAlgebra_apply, prod_coe_sort 𝔐 fun M ↦ activity g G
      (D.restrictParamTerm K (Cubes.marksIn (K.markedCover g G) M) (f M) c O l 0) M]

/-- **`lem:fluctuation-identity`(iii): `𝖧(Z) = ⊗_C 𝖧_{𝔊(C)}(C)` over the linked classes `C` of
`Z`** (Core: "for every nonempty union `Z` of cubes of `π_{n+1}`, […] if `D^# ⊂ Z`,
`𝖧(Z) = ⊗_C 𝖧_{𝔊(C)}(C)`, the product over the linked classes `C` of `Z`, the tensor product of
the spaces of all the factors being identified with the product over the classes of the products
over `𝔊(C)`"): for products `f_C` of the marked factors of the classes with values in complete
spaces `F_C`, and a product `m x = J((f_C(x|𝔊(C)))_C)` of all the marked factors for a continuous
multilinear `J` of the `F_C` (the identification of the Core), `𝖧(Z) = J((𝖧_{𝔊(C)}(C))_C)` for a
nonempty union `Z ⊇ D^#` of cubes of `π_{n+1}`, under the hypotheses of
`activity_union_of_separated`.  The vanishing part of (iii) is
`FluctuationData.activity_paramTerm_eq_zero_of_not_subset` and
`FluctuationData.activity_paramTerm_eq_zero_of_disjoint`; the factorisation over the connected
components of a union without marks is `activity_eq_prod_components`. -/
theorem activity_eq_comp_linkedClasses (hc : IsActivityTermConstants.{u} c γf CB cA CA)
    (hγ : 0 < γf) (hg : g.side ∣ G.side) {m : ContinuousMultilinearMap ℂ E E'}
    (hS : IsActivitySetting K D m ν 𝓛 κ E₀ εV t κ₁ δI M Xsup cA CA) (hK : K.IsProper)
    (hKc : K.IsConnected) (hO : IsBackgroundActivityOperators c K O κ₁ 𝓛 γf (cA / M ^ 4) CB)
    (hcl : IsClassLocal g G K c (O l)) (hl : l ∈ 𝓛) {Z : Finset G.Idx}
    (hZ : ∀ x, K.markedCover g G x ⊆ Z) (hZne : Z.Nonempty)
    {Fk : (Cubes.linkedClasses (K.markedCover g G) Z).parts → Type u}
    [∀ C, NormedAddCommGroup (Fk C)] [∀ C, NormedSpace ℂ (Fk C)] [∀ C, CompleteSpace (Fk C)]
    (J : ContinuousMultilinearMap ℂ Fk E')
    (f : ∀ C : (Cubes.linkedClasses (K.markedCover g G) Z).parts,
      ContinuousMultilinearMap ℂ (fun x : Cubes.marksIn (K.markedCover g G) C ↦ E x) (Fk C))
    (hm : ∀ x, m x = J fun C ↦ f C fun i ↦ x i) :
    activity g G (D.paramTerm K m c O l 0) Z =
      J fun C ↦ activity g G
        (D.restrictParamTerm K (Cubes.marksIn (K.markedCover g G) C) (f C) c O l 0) C := by
  have h := hc.activity_sup_eq_comp_marksIn hγ hg hS hK hKc hO hcl hl
    (fun C hC C' hC' h ↦ (Cubes.separated_of_mem_parts_linkedClasses hC hC' h).1)
    (Finpartition.parts_nonempty _ hZne.ne_empty) (fun _ ↦ Finpartition.nonempty_of_mem_parts _)
    (fun x ↦ ?_) J f hm
  · rwa [Finpartition.sup_parts] at h
  obtain ⟨C, ⟨hC, hx⟩, -⟩ := Cubes.existsUnique_mem_marksIn (hZ x) (hK.markedCover_nonempty x)
  exact ⟨C, hC, Cubes.mem_marksIn.1 hx⟩

/-- **`lem:fluctuation-identity`(iii): `𝖧(Z) = Π_C 𝖧_{𝔊(C)}(C)`, the product over the linked
classes `C` of `Z`**, for marked factors with values in any finite-dimensional spaces whose product
`m` takes values in a complete normed commutative `ℂ`-algebra `𝔸` and factorises over the linked
classes, `m x = Π_C f_C(x|𝔊(C))`: `activity_eq_comp_linkedClasses` for the product `J = Π_C` of
`𝔸`. -/
theorem activity_eq_prod_linkedClasses (hc : IsActivityTermConstants.{u} c γf CB cA CA)
    (hγ : 0 < γf) (hg : g.side ∣ G.side) {m : ContinuousMultilinearMap ℂ E 𝔸}
    (hS : IsActivitySetting K D m ν 𝓛 κ E₀ εV t κ₁ δI M Xsup cA CA) (hK : K.IsProper)
    (hKc : K.IsConnected) (hO : IsBackgroundActivityOperators c K O κ₁ 𝓛 γf (cA / M ^ 4) CB)
    (hcl : IsClassLocal g G K c (O l)) (hl : l ∈ 𝓛) {Z : Finset G.Idx}
    (hZ : ∀ x, K.markedCover g G x ⊆ Z) (hZne : Z.Nonempty)
    (f : ∀ C, ContinuousMultilinearMap ℂ (fun x : Cubes.marksIn (K.markedCover g G) C ↦ E x) 𝔸)
    (hm : ∀ x, m x = ∏ C ∈ (Cubes.linkedClasses (K.markedCover g G) Z).parts, f C fun i ↦ x i) :
    activity g G (D.paramTerm K m c O l 0) Z =
      ∏ C ∈ (Cubes.linkedClasses (K.markedCover g G) Z).parts, activity g G
        (D.restrictParamTerm K (Cubes.marksIn (K.markedCover g G) C) (f C) c O l 0) C := by
  rw [hc.activity_eq_comp_linkedClasses hγ hg hS hK hKc hO hcl hl hZ hZne
      (ContinuousMultilinearMap.mkPiAlgebra ℂ _ 𝔸) (fun C ↦ f C) fun x ↦ by
        rw [hm, ContinuousMultilinearMap.mkPiAlgebra_apply]
        exact (prod_coe_sort _ fun C ↦ f C fun i ↦ x i).symm,
    ContinuousMultilinearMap.mkPiAlgebra_apply, prod_coe_sort _ fun C ↦ activity g G
      (D.restrictParamTerm K (Cubes.marksIn (K.markedCover g G) C) (f C) c O l 0) C]

/-- **`𝖧(⋃ 𝔐) = ⊗_{M ∈ 𝔐} 𝖧_{𝔊(M)}(M)` for a family of marked polymers** (Core,
`lem:fluctuation-identity`(iii), as used in (iv) and `eq:marked-polymer-sum`): for a splitting `s`
of the product `m` of the marked factors over the partitions of the marks
(`ContinuousMultilinearMap.PartitionSplitting`: products `f_S` of the marked factors of the sets
`S` of marks, and the identifications `J_𝔓` of the tensor products), and a family `𝔐` of marked
polymers whose sets `𝔊(M)` form a partition of the marks (`Cubes.IsMarkedFamily`), the activity of
the union of the members of `𝔐` is `J` of the partition `(𝔊(M))_{M ∈ 𝔐}` at the activities
`𝖧_{𝔊(M)}(M)` of the data with the marks of `𝔊(M)` and the product `f_{𝔊(M)}`, under the
hypotheses of `activity_union_of_separated`.  The marks are nonempty: without them `𝔐 = ∅` and
`𝖧(⋃ ∅) = 0`. -/
theorem activity_sup_eq_glueAlong [DecidableEq 𝔊] [Nonempty 𝔊]
    (hc : IsActivityTermConstants.{u} c γf CB cA CA) (hγ : 0 < γf) (hg : g.side ∣ G.side)
    {m : ContinuousMultilinearMap ℂ E E'}
    (hS : IsActivitySetting K D m ν 𝓛 κ E₀ εV t κ₁ δI M Xsup cA CA) (hK : K.IsProper)
    (hKc : K.IsConnected) (hO : IsBackgroundActivityOperators c K O κ₁ 𝓛 γf (cA / M ^ 4) CB)
    (hcl : IsClassLocal g G K c (O l)) (hl : l ∈ 𝓛) {V : Finset 𝔊 → Type u}
    [∀ S, NormedAddCommGroup (V S)] [∀ S, NormedSpace ℂ (V S)] [∀ S, CompleteSpace (V S)]
    (s : m.PartitionSplitting V) {𝔐 : Finset (Finset G.Idx)}
    (h𝔐 : Cubes.IsMarkedFamily (K.markedCover g G) 𝔐) :
    activity g G (D.paramTerm K m c O l 0) (𝔐.sup id) =
      s.glueAlong (Cubes.marksIn (K.markedCover g G)) 𝔐 fun M ↦ activity g G
        (D.restrictParamTerm K (Cubes.marksIn (K.markedCover g G) M)
          (s.blockProd (Cubes.marksIn (K.markedCover g G) M)) c O l 0) M := by
  obtain ⟨x⟩ := ‹Nonempty 𝔊›
  obtain ⟨M₀, ⟨hM₀, -⟩, -⟩ := h𝔐.existsUnique_mem_marksIn x
  refine hc.activity_sup_eq_comp_marksIn hγ hg hS hK hKc hO hcl hl h𝔐.pairwise_separated
    ⟨M₀, hM₀⟩ (fun M hM ↦ ?_) (fun x ↦ ?_) _ _
    (s.apply_eq_glueAlong h𝔐.indexedPartition)
  · obtain ⟨y, hy⟩ := h𝔐.marksIn_nonempty hM
    exact (hK.markedCover_nonempty y).mono (Cubes.mem_marksIn.1 hy)
  · obtain ⟨M, ⟨hM, hx⟩, -⟩ := h𝔐.existsUnique_mem_marksIn x
    exact ⟨M, hM, Cubes.mem_marksIn.1 hx⟩

end Marks

/-! ### Marked factors with values in a commutative algebra -/

section Algebra

variable [FiniteDimensional ℂ 𝔸] [MeasurableSpace 𝔸] [BorelSpace 𝔸] {𝔊 : Type u} [Fintype 𝔊]
  {K : FluctuationGeometry T ι 𝔊 g.Idx} {D : FluctuationData T F P ι 𝔊 fun _ ↦ 𝔸}

/-- **`𝖧(⋃ 𝔐) = Π_{M ∈ 𝔐} 𝖧_{𝔊(M)}(M)` for marked factors with values in `𝔸`** (Core,
`lem:fluctuation-identity`(iii)): for marked factors with values in a finite-dimensional complete
normed commutative `ℂ`-algebra `𝔸` and their product `m = Π_G`, and for a nonempty finite set `𝔐`
of nonempty unions of cubes of `π_{n+1}` which pairwise share no cube and no wall, such that every
set `D_G` lies in a member of `𝔐`, the activity of the union of the members of `𝔐` is the product
of the activities `𝖧_{𝔊(M)}(M)` of the data with the marked factors of `𝔊(M)` and their product
`Π_{G ∈ 𝔊(M)}`, under the hypotheses of `activity_union_of_separated`. -/
theorem activity_sup_eq_prod_mkPiAlgebra (hc : IsActivityTermConstants.{u} c γf CB cA CA)
    (hγ : 0 < γf) (hg : g.side ∣ G.side)
    (hS : IsActivitySetting K D (ContinuousMultilinearMap.mkPiAlgebra ℂ 𝔊 𝔸) ν 𝓛 κ E₀ εV t κ₁ δI M
      Xsup cA CA)
    (hK : K.IsProper) (hKc : K.IsConnected)
    (hO : IsBackgroundActivityOperators c K O κ₁ 𝓛 γf (cA / M ^ 4) CB)
    (hcl : IsClassLocal g G K c (O l)) (hl : l ∈ 𝓛) {𝔐 : Finset (Finset G.Idx)}
    (h𝔐 : (𝔐 : Set (Finset G.Idx)).Pairwise fun M M' ↦
      (wallGraph (ZMod G.num)).Separated (M : Set G.Idx) M')
    (hne : 𝔐.Nonempty) (hM : ∀ M ∈ 𝔐, M.Nonempty)
    (hD : ∀ x, ∃ M ∈ 𝔐, K.markedCover g G x ⊆ M) :
    activity g G (D.paramTerm K (ContinuousMultilinearMap.mkPiAlgebra ℂ 𝔊 𝔸) c O l 0) (𝔐.sup id) =
      ∏ M ∈ 𝔐, activity g G
        (D.restrictParamTerm K (Cubes.marksIn (K.markedCover g G) M)
          (ContinuousMultilinearMap.mkPiAlgebra ℂ (Cubes.marksIn (K.markedCover g G) M) 𝔸)
          c O l 0) M :=
  hc.activity_sup_eq_prod_marksIn hγ hg hS hK hKc hO hcl hl h𝔐 hne hM hD _ fun x ↦ by
    simp only [ContinuousMultilinearMap.mkPiAlgebra_apply, prod_coe_sort]
    exact Cubes.prod_eq_prod_marksIn (fun M hM M' hM' h ↦ disjoint_coe.1 (h𝔐 hM hM' h).disjoint)
      (hK.markedCover_nonempty) hD x

/-- **`𝖧(⋃ 𝔐) = Π_{M ∈ 𝔐} 𝖧_{𝔊(M)}(M)` for a family of marked polymers** (Core,
`lem:fluctuation-identity`(iii), as used in (iv) and `eq:marked-polymer-sum`): for marked factors
with values in a finite-dimensional complete normed commutative `ℂ`-algebra `𝔸`, their product
`m = Π_G`, and a family `𝔐` of marked polymers whose sets `𝔊(M)` form a partition of the marks
(`Cubes.IsMarkedFamily`), under the hypotheses of `activity_union_of_separated`. -/
theorem activity_sup_eq_prod_of_isMarkedFamily [Nonempty 𝔊]
    (hc : IsActivityTermConstants.{u} c γf CB cA CA) (hγ : 0 < γf) (hg : g.side ∣ G.side)
    (hS : IsActivitySetting K D (ContinuousMultilinearMap.mkPiAlgebra ℂ 𝔊 𝔸) ν 𝓛 κ E₀ εV t κ₁ δI M
      Xsup cA CA)
    (hK : K.IsProper) (hKc : K.IsConnected)
    (hO : IsBackgroundActivityOperators c K O κ₁ 𝓛 γf (cA / M ^ 4) CB)
    (hcl : IsClassLocal g G K c (O l)) (hl : l ∈ 𝓛) {𝔐 : Finset (Finset G.Idx)}
    (h𝔐 : Cubes.IsMarkedFamily (K.markedCover g G) 𝔐) :
    activity g G (D.paramTerm K (ContinuousMultilinearMap.mkPiAlgebra ℂ 𝔊 𝔸) c O l 0) (𝔐.sup id) =
      ∏ M ∈ 𝔐, activity g G
        (D.restrictParamTerm K (Cubes.marksIn (K.markedCover g G) M)
          (ContinuousMultilinearMap.mkPiAlgebra ℂ (Cubes.marksIn (K.markedCover g G) M) 𝔸)
          c O l 0) M := by
  classical
  rw [hc.activity_sup_eq_glueAlong hγ hg hS hK hKc hO hcl hl
    (ContinuousMultilinearMap.PartitionSplitting.mkPiAlgebra ℂ 𝔊 𝔸) h𝔐,
    ← h𝔐.mkPiAlgebra_glueAlong ℂ]
  rfl

end Algebra

end IsActivityTermConstants

/-! ### `eq:marked-polymer-sum` with the tensor product over the marked polymers -/

namespace IsFluctuationIdentitySetting

section Splitting

variable {F W : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] [NormedAddCommGroup W] [NormedSpace ℂ W]
  {c : FibrePairing F W} {γf CB cA CA : ℝ}
  {T ι 𝔊 P : Type} {E : 𝔊 → Type} [Fintype T] [DecidableEq T] [Fintype ι] [Fintype 𝔊]
  [DecidableEq 𝔊] [NormedAddCommGroup P] [NormedSpace ℂ P] [∀ G, NormedAddCommGroup (E G)]
  [∀ G, NormedSpace ℂ (E G)] [∀ G, FiniteDimensional ℂ (E G)] [∀ G, MeasurableSpace (E G)]
  [∀ G, BorelSpace (E G)] {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℂ E'] [CompleteSpace E']
  {n : ℕ} [NeZero n] {g G : CubeGrid n} {K : FluctuationGeometry T ι 𝔊 g.Idx}
  {D : FluctuationData T F P ι 𝔊 E} {m : ContinuousMultilinearMap ℂ E E'} {ν : Seminorm ℝ F}
  {𝓛 : Set P} {κ E₀ εV t κ₁ δI M Xsup : ℝ}
  {O : P → Finset g.Idx → (G.Idx → ℂ) → ConditioningOperators T W} {l : P}
  {Γ : QuadraticForm ℝ (T → F)} {Tr : PiLp 2 (fun _ : T ↦ F) →L[ℝ] (T → F)} {Λ : Finset G.Idx}
  {V : Finset 𝔊 → Type} [∀ S, NormedAddCommGroup (V S)] [∀ S, NormedSpace ℂ (V S)]
  [∀ S, CompleteSpace (V S)]

/-- **`𝖧(⋃ 𝔐) = ⊗_{M ∈ 𝔐} 𝖧_{𝔊(M)}(M)` in the setting of `lem:fluctuation-identity`**:
`IsActivityTermConstants.activity_sup_eq_glueAlong` with the hypotheses of the setting. -/
theorem activity_sup_eq_glueAlong [Nonempty 𝔊]
    (h : IsFluctuationIdentitySetting c γf CB cA CA K D m ν 𝓛 κ E₀ εV t κ₁ δI M Xsup O Γ Tr l Λ)
    (s : m.PartitionSplitting V) {𝔐 : Finset (Finset G.Idx)}
    (h𝔐 : Cubes.IsMarkedFamily (K.markedCover g G) 𝔐) :
    activity g G (D.paramTerm K m c O l 0) (𝔐.sup id) =
      s.glueAlong (Cubes.marksIn (K.markedCover g G)) 𝔐 fun M ↦ activity g G
        (D.restrictParamTerm K (Cubes.marksIn (K.markedCover g G) M)
          (s.blockProd (Cubes.marksIn (K.markedCover g G) M)) c O l 0) M :=
  h.isActivityTermConstants.activity_sup_eq_glueAlong h.γf_pos h.side_dvd h.toIsActivitySetting
    h.isProper h.isConnected h.isBackgroundActivityOperators h.isClassLocal h.param_mem s h𝔐

open scoped Classical in
/-- **`𝖨 = Σ_𝔐 Ξ(𝔐) ⊗_{M ∈ 𝔐} 𝖧_{𝔊(M)}(M)`** (Core, the first display of the proof of
`lem:marked-expansion`), with upstream's `Ξ(𝔐)` (`CoreLean.PolymerGrid.Xim`), in the setting of
`lem:fluctuation-identity`, for a splitting `s` of the product `m` of the marked factors over the
partitions of the marks (`ContinuousMultilinearMap.PartitionSplitting`): the tensor product
`⊗_{M ∈ 𝔐}` is the map `J` of the partition `(𝔊(M))_{M ∈ 𝔐}` of the marks
(`ContinuousMultilinearMap.PartitionSplitting.glueAlong`), and `𝖧_{𝔊(M)}` the activity of the
data with the marked factors of `𝔊(M)` and their product `f_{𝔊(M)}`.  With or without marks:
without marks `𝔐 = ∅` is the only family, and its term is `Ξ(∅) • J_∅()`, the empty tensor
product `J_∅() = m()`. -/
theorem integral_eq_sum_xim_smul_glueAlong
    (h : IsFluctuationIdentitySetting c γf CB cA CA K D m ν 𝓛 κ E₀ εV t κ₁ δI M Xsup O Γ Tr l Λ)
    (s : m.PartitionSplitting V) :
    D.integral m Γ l =
      ∑ 𝔐 with Cubes.IsMarkedFamily (K.markedCover g G) 𝔐,
        CoreLean.PolymerGrid.Xim (Cubes.polymersMeeting Λ)
            (fun Z ↦ D.vacuumActivity g G K c O l 0 Z) 𝔐 •
          s.glueAlong (Cubes.marksIn (K.markedCover g G)) 𝔐 fun M ↦ activity g G
            (D.restrictParamTerm K (Cubes.marksIn (K.markedCover g G) M)
              (s.blockProd (Cubes.marksIn (K.markedCover g G) M)) c O l 0) M := by
  cases isEmpty_or_nonempty 𝔊
  · rw [h.integral_eq_xim_empty_smul, Cubes.sum_isMarkedFamily_of_isEmpty,
      s.apply_eq_glueAlong (Cubes.isMarkedFamily_iff_eq_empty.2 rfl).indexedPartition]
    exact congrArg _ (congrArg _ (funext fun M ↦ (notMem_empty _ M.2).elim))
  rw [h.integral_eq_sum_xim_smul]
  exact sum_congr rfl fun 𝔐 h𝔐 ↦ by rw [h.activity_sup_eq_glueAlong s (mem_filter.1 h𝔐).2]

open scoped Classical in
/-- **`eq:marked-polymer-sum`** (Core, `lem:fluctuation-identity`(iv)): in the setting of
`lem:fluctuation-identity`, for a splitting `s` of the product `m` of the marked factors over the
partitions of the marks (`ContinuousMultilinearMap.PartitionSplitting`), the fluctuation integral
at the background is the sum over the pairs `(𝔐, 𝒵)` of `integral_eq_sum_markedPairs` of
`(Π_{Z ∈ 𝒵} 𝖧_∅(Z)) • ⊗_{M ∈ 𝔐} 𝖧_{𝔊(M)}(M)`, the tensor product `⊗_{M ∈ 𝔐}` being the map `J`
of the partition `(𝔊(M))_{M ∈ 𝔐}` of the marks
(`ContinuousMultilinearMap.PartitionSplitting.glueAlong`) and `𝖧_{𝔊(M)}` the activity of the
data with the marked factors of `𝔊(M)` and their product `f_{𝔊(M)}`.  With or without marks:
without marks `𝔐 = ∅` is the only family and the statement is `eq:fluctuation-polymers` times
`m()`, as in the Core ("for `𝔊 = ∅` this is `eq:fluctuation-polymers`"). -/
theorem integral_eq_sum_markedPairs_glueAlong
    (h : IsFluctuationIdentitySetting c γf CB cA CA K D m ν 𝓛 κ E₀ εV t κ₁ δI M Xsup O Γ Tr l Λ)
    (s : m.PartitionSplitting V) :
    D.integral m Γ l =
      ∑ 𝔐 with Cubes.IsMarkedFamily (K.markedCover g G) 𝔐,
        ∑ 𝒵 ∈ (Cubes.polymersMeeting Λ).powerset with Cubes.IsCompatibleFamily 𝔐 𝒵,
          (∏ Z ∈ 𝒵, D.vacuumActivity g G K c O l 0 Z) •
            s.glueAlong (Cubes.marksIn (K.markedCover g G)) 𝔐 fun M ↦ activity g G
              (D.restrictParamTerm K (Cubes.marksIn (K.markedCover g G) M)
                (s.blockProd (Cubes.marksIn (K.markedCover g G) M)) c O l 0) M := by
  rw [h.integral_eq_sum_xim_smul_glueAlong s]
  refine sum_congr rfl fun 𝔐 _ ↦ ?_
  rw [← sum_smul, Cubes.sum_isCompatibleFamily_eq_polymerSum _
    fun _ ↦ Cubes.isConn_of_mem_polymersMeeting, Cubes.xim_eq_polymerSum_compatibleWith]

end Splitting

end IsFluctuationIdentitySetting

/-! ### `eq:marked-polymer-sum` with the product over the marked polymers -/

namespace IsFluctuationIdentitySetting

variable {F W : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] [NormedAddCommGroup W] [NormedSpace ℂ W]
  {c : FibrePairing F W} {γf CB cA CA : ℝ}
  {T ι 𝔊 P 𝔸 : Type} [Fintype T] [DecidableEq T] [Fintype ι] [Fintype 𝔊] [NormedAddCommGroup P]
  [NormedSpace ℂ P] [NormedCommRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸]
  [FiniteDimensional ℂ 𝔸] [MeasurableSpace 𝔸] [BorelSpace 𝔸] {n : ℕ} [NeZero n]
  {g G : CubeGrid n} {K : FluctuationGeometry T ι 𝔊 g.Idx}
  {D : FluctuationData T F P ι 𝔊 fun _ ↦ 𝔸} {ν : Seminorm ℝ F} {𝓛 : Set P}
  {κ E₀ εV t κ₁ δI M Xsup : ℝ} {O : P → Finset g.Idx → (G.Idx → ℂ) → ConditioningOperators T W}
  {l : P} {Γ : QuadraticForm ℝ (T → F)} {Tr : PiLp 2 (fun _ : T ↦ F) →L[ℝ] (T → F)}
  {Λ : Finset G.Idx}

/-- **`𝖧(⋃ 𝔐) = Π_{M ∈ 𝔐} 𝖧_{𝔊(M)}(M)` in the setting of `lem:fluctuation-identity`**:
`IsActivityTermConstants.activity_sup_eq_prod_of_isMarkedFamily` with the hypotheses of the
setting. -/
theorem activity_sup_eq_prod_of_isMarkedFamily [Nonempty 𝔊]
    (h : IsFluctuationIdentitySetting c γf CB cA CA K D
      (ContinuousMultilinearMap.mkPiAlgebra ℂ 𝔊 𝔸) ν 𝓛 κ E₀ εV t κ₁ δI M Xsup O Γ Tr l Λ)
    {𝔐 : Finset (Finset G.Idx)} (h𝔐 : Cubes.IsMarkedFamily (K.markedCover g G) 𝔐) :
    activity g G (D.paramTerm K (ContinuousMultilinearMap.mkPiAlgebra ℂ 𝔊 𝔸) c O l 0) (𝔐.sup id) =
      ∏ M ∈ 𝔐, activity g G
        (D.restrictParamTerm K (Cubes.marksIn (K.markedCover g G) M)
          (ContinuousMultilinearMap.mkPiAlgebra ℂ (Cubes.marksIn (K.markedCover g G) M) 𝔸)
          c O l 0) M :=
  h.isActivityTermConstants.activity_sup_eq_prod_of_isMarkedFamily h.γf_pos h.side_dvd
    h.toIsActivitySetting h.isProper h.isConnected h.isBackgroundActivityOperators h.isClassLocal
    h.param_mem h𝔐

open scoped Classical in
/-- **`𝖨 = Σ_𝔐 Ξ(𝔐) Π_{M ∈ 𝔐} 𝖧_{𝔊(M)}(M)`** (Core, the proof of `lem:marked-expansion`), with
upstream's `Ξ(𝔐)` (`CoreLean.PolymerGrid.Xim`) and the Core's `c(𝔐) = ⊗_{M ∈ 𝔐} 𝖧_{𝔊(M)}(M)`, here
the product in `𝔸`, for marked factors with values in a finite-dimensional complete normed
commutative `ℂ`-algebra `𝔸` and their product `m = Π_G`, in the setting of
`lem:fluctuation-identity`.  Without marks, `𝔐 = ∅` is the only family and the statement is
`𝖨 = Ξ(∅) • 1` (`integral_eq_xim_empty_smul`). -/
theorem integral_eq_sum_xim_smul_prod
    (h : IsFluctuationIdentitySetting c γf CB cA CA K D
      (ContinuousMultilinearMap.mkPiAlgebra ℂ 𝔊 𝔸) ν 𝓛 κ E₀ εV t κ₁ δI M Xsup O Γ Tr l Λ) :
    D.integral (ContinuousMultilinearMap.mkPiAlgebra ℂ 𝔊 𝔸) Γ l =
      ∑ 𝔐 with Cubes.IsMarkedFamily (K.markedCover g G) 𝔐,
        CoreLean.PolymerGrid.Xim (Cubes.polymersMeeting Λ)
            (fun Z ↦ D.vacuumActivity g G K c O l 0 Z) 𝔐 •
          ∏ M ∈ 𝔐, activity g G
            (D.restrictParamTerm K (Cubes.marksIn (K.markedCover g G) M)
              (ContinuousMultilinearMap.mkPiAlgebra ℂ (Cubes.marksIn (K.markedCover g G) M) 𝔸)
              c O l 0) M := by
  classical
  rw [h.integral_eq_sum_xim_smul_glueAlong
    (ContinuousMultilinearMap.PartitionSplitting.mkPiAlgebra ℂ 𝔊 𝔸)]
  exact sum_congr rfl fun 𝔐 h𝔐 ↦ by
    rw [← (mem_filter.1 h𝔐).2.mkPiAlgebra_glueAlong ℂ]
    rfl

open scoped Classical in
/-- **`eq:marked-polymer-sum` with the Core's product over the marked polymers** (Core,
`lem:fluctuation-identity`(iv)): for marked factors with values in a finite-dimensional complete
normed commutative `ℂ`-algebra `𝔸` and their product `m = Π_G`, in the setting of
`lem:fluctuation-identity`, the fluctuation integral at the background is the sum over the pairs
`(𝔐, 𝒵)` of `integral_eq_sum_markedPairs` of `(Π_{Z ∈ 𝒵} 𝖧_∅(Z)) • Π_{M ∈ 𝔐} 𝖧_{𝔊(M)}(M)`, with
`𝖧_{𝔊(M)}` the activities of the data with the marked factors of `𝔊(M)` and their product
(`activity_sup_eq_prod_of_isMarkedFamily`).  Without marks, `𝔐 = ∅` is the only family and the
statement is `eq:fluctuation-polymers` times `1`, as in the Core ("for `𝔊 = ∅` this is
`eq:fluctuation-polymers`"). -/
theorem integral_eq_sum_markedPairs_prod
    (h : IsFluctuationIdentitySetting c γf CB cA CA K D
      (ContinuousMultilinearMap.mkPiAlgebra ℂ 𝔊 𝔸) ν 𝓛 κ E₀ εV t κ₁ δI M Xsup O Γ Tr l Λ) :
    D.integral (ContinuousMultilinearMap.mkPiAlgebra ℂ 𝔊 𝔸) Γ l =
      ∑ 𝔐 with Cubes.IsMarkedFamily (K.markedCover g G) 𝔐,
        ∑ 𝒵 ∈ (Cubes.polymersMeeting Λ).powerset with Cubes.IsCompatibleFamily 𝔐 𝒵,
          (∏ Z ∈ 𝒵, D.vacuumActivity g G K c O l 0 Z) •
            ∏ M ∈ 𝔐, activity g G
              (D.restrictParamTerm K (Cubes.marksIn (K.markedCover g G) M)
                (ContinuousMultilinearMap.mkPiAlgebra ℂ (Cubes.marksIn (K.markedCover g G) M) 𝔸)
                c O l 0) M := by
  classical
  rw [h.integral_eq_sum_markedPairs_glueAlong
    (ContinuousMultilinearMap.PartitionSplitting.mkPiAlgebra ℂ 𝔊 𝔸)]
  exact sum_congr rfl fun 𝔐 h𝔐 ↦ sum_congr rfl fun _ _ ↦ by
    rw [← (mem_filter.1 h𝔐).2.mkPiAlgebra_glueAlong ℂ]
    rfl

end IsFluctuationIdentitySetting

end CoreLean.WilsonLoop
