module

public import CoreLean.WilsonLoop.Core.BlochVertexFamily
public import CoreLean.WilsonLoop.Core.BondStencilCovariance
public import CoreLean.WilsonLoop.Core.ChainReferenceStencil
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.BilinearAdjoint

/-!
# Local bilinear maps on the levels of the chain paired with a field

The second-order parts of the averages of the Core are local bilinear maps `S_z(A, A')` of two
`1`-forms of a level, with values on the bonds of a coarser level, which depend on a field `z`
through the configuration `e^{iz}`: `𝖢^{(2)}` of Core `def:landau-operators`(iii) and `C̃^{(2)}` of
Core `def:unit-average`(i).  They enter the operators of a step paired with a field `w` on the
coarser bonds, as the operator `F(z, w)` with `⟨F(z, w) A, A'⟩ = ⟨w, S_z(A', A)⟩`.

If `S` is one local function of its arguments on all the tori of the chain (`IsLevelLocalBilinear`),
then `F` is one decimated bond-local stencil in the pair `(z, w)`, `w` being read from a field on
the bonds of the level, and so a Bloch vertex family (Supplement `S-sec:symbols`,
`S-eq:vertex-symbols`).

## Main definitions

* `ZeroCouplingSetting.IsLevelLocalBilinear`: the locality of a family of bilinear maps.
* `levelPairingFamily`: the family `F(z, w)`.

## Main statements

* `ZeroCouplingSetting.IsLevelLocalBilinear.isDecimatedBondLocalStencil`: **one stencil** on all the
  large tori.
* `ZeroCouplingSetting.IsLevelLocalBilinear.exists_isBlochFibreFamilyAlong`: the vertices.

## References

Core `def:landau-operators`(ii)–(iii), `def:unit-average`(i), `prop:relative-average-order`(i).
Supplement `S-sec:symbols`, `S-eq:vertex-symbols`, `S-prop:current-terms`(d).
-/

@[expose] public section

open Filter Representation
open scoped Matrix.Norms.L2Operator LinearMap.ModuleTopology RealInnerProductSpace

noncomputable section

namespace CoreLean.WilsonLoop

open LatticePaths

/-! ### The pairing with a field -/

section Pairing

open GaugeGroup

variable {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput} {Y : Type*} [Fintype Y] {M : ℕ} [NeZero M]

/-- **The operators `F(z, w)` with `⟨F(z, w) A, A'⟩ = ⟨w, S_z(A', A)⟩`**, as a family in a field
`(z, w)` on the bonds of the level, `w` being read at the bonds `κ` (Core
`def:landau-operators`(iii), `eq:unit-form`). -/
def levelPairingFamily (κ : Y → Fin 4 × Site M)
    (S : (Fin 4 × Site M → LieSpace hG) →
      LieSpace.L2 hG (Fin 4 × Site M) →ₗ[ℝ]
        LieSpace.L2 hG (Fin 4 × Site M) →ₗ[ℝ]
          LieSpace.L2 hG Y)
    (b : Fin 4 × Site M →
      LieSpace hG × LieSpace hG) :
    LieSpace.L2 hG (Fin 4 × Site M) →L[ℝ]
      LieSpace.L2 hG (Fin 4 × Site M) :=
  LinearMap.toContinuousLinearMap
    ((S fun x ↦ (b x).1).pairingOperator (WithLp.toLp 2 fun y ↦ (b (κ y)).2))

variable {κ : Y → Fin 4 × Site M}
  {S : (Fin 4 × Site M → LieSpace hG) → LieSpace.L2 hG (Fin 4 × Site M) →ₗ[ℝ]
    LieSpace.L2 hG (Fin 4 × Site M) →ₗ[ℝ] LieSpace.L2 hG Y}

/-- A matrix element of `F(z, w)`. -/
theorem inner_levelPairingFamily
    (b : Fin 4 × Site M →
      LieSpace hG × LieSpace hG)
    (A A' : LieSpace.L2 hG (Fin 4 × Site M)) :
    ⟪levelPairingFamily κ S b A, A'⟫ =
      ∑ y, ⟪(b (κ y)).2, (S (fun x ↦ (b x).1) A' A).ofLp y⟫ :=
  (LinearMap.inner_pairingOperator_left _ _ _ _).trans (PiLp.inner_apply _ _)

/-- The value of `F(z, w) A` at a bond. -/
theorem inner_levelPairingFamily_apply
    (b : Fin 4 × Site M →
      LieSpace hG × LieSpace hG)
    (A : LieSpace.L2 hG (Fin 4 × Site M)) (x : Fin 4 × Site M)
    (X : LieSpace hG) :
    ⟪(levelPairingFamily κ S b A).ofLp x, X⟫ =
      ∑ y, ⟪(b (κ y)).2, (S (fun x ↦ (b x).1) (PiLp.single 2 x X) A).ofLp y⟫ := by
  rw [← inner_levelPairingFamily, PiLp.inner_apply, Finset.sum_eq_single x]
  · rw [PiLp.ofLp_single, Pi.single_eq_same]
  · intro y _ hy
    rw [PiLp.ofLp_single, Pi.single_eq_of_ne hy, inner_zero_right]
  · exact fun hx ↦ (hx (Finset.mem_univ _)).elim

@[simp]
theorem levelPairingFamily_zero : levelPairingFamily κ S 0 = 0 := by
  refine ContinuousLinearMap.ext fun A ↦ ext_inner_right ℝ fun A' ↦ ?_
  rw [inner_levelPairingFamily]
  simp

/-- `F` is analytic at `0` if `z ↦ S_z(A, A')` is. -/
theorem analyticAt_levelPairingFamily (hS : ∀ A A', AnalyticAt ℝ (fun z ↦ S z A A') 0) :
    AnalyticAt ℝ (levelPairingFamily κ S) 0 := by
  refine analyticAt_toContinuousLinearMap_iff_inner.2 fun A A' ↦ ?_
  let z : (Fin 4 × Site M → LieSpace hG × LieSpace hG) →L[ℝ] (Fin 4 × Site M → LieSpace hG) :=
    .pi fun x ↦ (ContinuousLinearMap.fst ℝ _ _).comp (.proj x)
  have hT := AnalyticAt.comp_of_eq (g := fun z ↦ S z A' A) (hS A' A) (z.analyticAt 0) (map_zero z)
  let W : (Fin 4 × Site M → LieSpace hG × LieSpace hG) →ₗ[ℝ] LieSpace.L2 hG Y :=
    { toFun := fun b ↦ WithLp.toLp 2 fun y ↦ (b (κ y)).2
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  refine (((innerSL ℝ).analyticAt_bilinear _).comp₂ (W.toContinuousLinearMap.analyticAt 0)
    hT).congr (.of_forall fun b ↦ ?_)
  exact (LinearMap.inner_pairingOperator_right (S fun x ↦ (b x).1)
    (WithLp.toLp 2 fun y ↦ (b (κ y)).2) A A').symm

end Pairing

namespace ZeroCouplingSetting

open GaugeGroup GridMaps MultiscaleAverages
open scoped TowerAction LevelAction

attribute [local instance] AddAction.prodSnd

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L) {n i m m' : ℕ}

local notation "h𝔤" => G.lieInput_of_compactSpace
local notation "𝔤ᶜ" => G.lieCSubmodule h𝔤

/-! ### Local bilinear maps -/

section Local

variable {D' : Type*} {Y : ℕ → Type*} [∀ m, Fintype (Y m)]
  [∀ m, AddAction (Site ((P.chainScales n m).cellNum (n + 1))) (Y m)]

variable (n i) in
/-- **A family of bilinear maps `S_z(A, A')` of the `1`-forms of the level `i` which is one local
function on all the tori** (Supplement `S-sec:symbols`, "Symbols"; Core
`prop:relative-average-order`(i)): the value at a point `d` of the cell `a` depends on the values of
`z`, `A`, `A'` at the displacements bounded by `R` from the centre of `a`, in the same way on every
torus which contains this box without overlap.  The bond `κ` of the level at which a field on the
points of the cells is read is at a bounded displacement, the same for all the cells. -/
structure IsLevelLocalBilinear
    (c' : ∀ m, AddAction.FundamentalChart (Site ((P.chainScales n m).cellNum (n + 1))) D' (Y m))
    (κ : ∀ m, Y m → Fin 4 × Site (P.levelSize n m i))
    (S : ∀ m, (Fin 4 × Site (P.levelSize n m i) → LieSpace G.lieInput_of_compactSpace) →
      LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m i)) →ₗ[ℝ]
        LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m i)) →ₗ[ℝ]
          LieSpace.L2 G.lieInput_of_compactSpace (Y m)) (R : ℕ) : Prop where
  agree : ∀ {m m' : ℕ}, 2 * R < P.levelSize n m i → 2 * R < P.levelSize n m' i →
    ∀ {z z' A₁ A₁' A₂ A₂'} {a : Site ((P.chainScales n m).cellNum (n + 1))}
      {a' : Site ((P.chainScales n m').cellNum (n + 1))},
      (∀ v : Fin 4 → ℤ, (∀ ν, |v ν| ≤ (R : ℤ)) → ∀ μ,
        z' (μ, ofs (P.towerTranslationHom n m' i a') v) =
          z (μ, ofs (P.towerTranslationHom n m i a) v)) →
      (∀ v : Fin 4 → ℤ, (∀ ν, |v ν| ≤ (R : ℤ)) → ∀ μ,
        A₁'.ofLp (μ, ofs (P.towerTranslationHom n m' i a') v) =
          A₁.ofLp (μ, ofs (P.towerTranslationHom n m i a) v)) →
      (∀ v : Fin 4 → ℤ, (∀ ν, |v ν| ≤ (R : ℤ)) → ∀ μ,
        A₂'.ofLp (μ, ofs (P.towerTranslationHom n m' i a') v) =
          A₂.ofLp (μ, ofs (P.towerTranslationHom n m i a) v)) →
      ∀ d, (S m' z' A₁' A₂').ofLp ((c' m').equiv (a', d)) =
        (S m z A₁ A₂).ofLp ((c' m).equiv (a, d))
  exists_offset : ∃ (μ : D' → Fin 4) (o : D' → Fin 4 → ℤ),
    (∀ d ν, |o d ν| ≤ ((R + L ^ (n + 1 - i) : ℕ) : ℤ)) ∧
      ∀ m a d, κ m ((c' m).equiv (a, d)) = (μ d, ofs (P.towerTranslationHom n m i a) (o d))

variable {P} [Finite D']
  {c' : ∀ m, AddAction.FundamentalChart (Site ((P.chainScales n m).cellNum (n + 1))) D' (Y m)}
  {κ : ∀ m, Y m → Fin 4 × Site (P.levelSize n m i)}
  {S : ∀ m, (Fin 4 × Site (P.levelSize n m i) → LieSpace G.lieInput_of_compactSpace) →
    LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m i)) →ₗ[ℝ]
      LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m i)) →ₗ[ℝ]
        LieSpace.L2 G.lieInput_of_compactSpace (Y m)} {R : ℕ}

omit [Finite D'] [∀ m, Fintype (Y m)] in
/-- **`S_z(A, A')` at a form `A` concentrated at one bond** vanishes at the points of the cells away
from the cell of that bond. -/
theorem IsLevelLocalBilinear.exists_ofs_eq_of_single_ne_zero
    (h : P.IsLevelLocalBilinear n i c' κ S R) (hi : i ≤ n + 1) (hm : 2 * R < P.levelSize n m i)
    {z : Fin 4 × Site (P.levelSize n m i) → LieSpace G.lieInput_of_compactSpace}
    {a p : Site ((P.chainScales n m).cellNum (n + 1))}
    {d : Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - i)))} {X : LieSpace G.lieInput_of_compactSpace}
    {A : LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m i))} {d' : D'}
    (h0 : (S m z (PiLp.single 2 ((P.towerBondChart n m i hi).equiv (a, d)) X) A).ofLp
        ((c' m).equiv (p, d')) ≠ 0) :
    ∃ k : Fin 4 → ℤ, (∀ ν, |k ν| ≤ ((R + L ^ (n + 1 - i) : ℕ) : ℤ)) ∧ ofs a k = p := by
  by_contra! hne
  refine h0 ?_
  have h0 := h.agree hm hm (z := z) (z' := z) (A₁ := 0) (A₂ := A) (A₂' := A)
    (A₁' := PiLp.single 2 ((P.towerBondChart n m i hi).equiv (a, d)) X)
    (a := p) (a' := p) (fun _ _ _ ↦ rfl) (fun v hv μ ↦ ?_) (fun _ _ _ ↦ rfl) d'
  · rw [h0, map_zero, LinearMap.zero_apply, PiLp.zero_apply]
  obtain ⟨q, t, hq, he⟩ := P.exists_towerBondChart_ofs_eq hi p hv μ
  rw [← he]
  suffices hc : (P.towerBondChart n m i hi).equiv (ofs p q, (μ, t)) ≠
      (P.towerBondChart n m i hi).equiv (a, d) by
    rw [PiLp.ofLp_single, Pi.single_eq_of_ne hc, PiLp.zero_apply]
  intro hc
  have hpa : ofs p q = a := congrArg Prod.fst ((Equiv.injective _) hc)
  refine hne (fun ν ↦ -q ν) (fun ν ↦ by simpa using hq ν) ?_
  rw [← hpa]
  funext ν
  simp [ofs]

/-- **One stencil for a local bilinear map paired with a field** (Supplement `S-sec:symbols`,
"Symbols"): on every torus at least as large as a reference torus `m'`, large with respect to the
range, the family `(z, w) ↦ F(z, w)` is the decimated bond-local stencil with the coefficients of
the reference torus. -/
theorem IsLevelLocalBilinear.isDecimatedBondLocalStencil (h : P.IsLevelLocalBilinear n i c' κ S R)
    (hi : i ≤ n + 1) {r : ℕ} (hr : r = R + L ^ (n + 1 - i))
    (hc : 2 * (L ^ (n + 1 - i) * r + r + L ^ (n + 1 - i)) < (P.chainScales n m').cellNum (n + 1))
    (hm : (P.chainScales n m').cellNum (n + 1) ≤ (P.chainScales n m).cellNum (n + 1)) :
    IsDecimatedBondLocalStencil (P.towerBondChart n m i hi) (P.towerBondChart n m i hi) id
      (P.towerTranslationHom n m i) ZMod.piValMinAbs Prod.fst (fun x ↦ ZMod.piValMinAbs x.2)
      (referenceStencilCoeff (P.towerBondChart n m' i hi) (P.towerBondChart n m' i hi)
        (levelPairingFamily (κ m') (S m')))
      (levelPairingFamily (κ m) (S m)) := by
  have := Fintype.ofFinite D'
  obtain ⟨μ', o, ho, hκ⟩ := h.exists_offset
  subst hr
  have hs : 0 < L ^ (n + 1 - i) := pow_pos P.odd_L.pos _
  have hsize (l : ℕ) :
      L ^ (n + 1 - i) * (P.chainScales n l).cellNum (n + 1) = P.levelSize n l i :=
    P.pow_mul_cellNum_eq_levelSize n l i hi
  have hle (l : ℕ) : (P.chainScales n l).cellNum (n + 1) ≤ P.levelSize n l i := by
    rw [← hsize l]; exact Nat.le_mul_of_pos_left _ hs
  have h1 := hle m
  have h2 := hle m'
  have h3 : R + L ^ (n + 1 - i) ≤ L ^ (n + 1 - i) * (R + L ^ (n + 1 - i)) :=
    Nat.le_mul_of_pos_left _ hs
  apply isDecimatedBondLocalStencil_of_reference
  intro b f a d g hg
  refine ext_inner_right ℝ fun X ↦ ?_
  let b' (x : Fin 4 × Site (P.levelSize n m' i)) :=
    b (x.1, ofs (P.towerTranslationHom n m i a) (ZMod.piValMinAbs x.2))
  change _ = ⟪(levelPairingFamily (κ m') (S m') b' g).ofLp _, X⟫
  rw [inner_levelPairingFamily_apply, inner_levelPairingFamily_apply,
    ← (c' m).equiv.sum_comp, ← (c' m').equiv.sum_comp, Fintype.sum_prod_type,
    Fintype.sum_prod_type]
  -- the displacement from the centre of `a` of a point near a cell at the displacement `k`
  have hb (k v : Fin 4 → ℤ) (hk : ∀ ν, |k ν| ≤ ((R + L ^ (n + 1 - i) : ℕ) : ℤ))
      (hv : ∀ ν, |v ν| ≤ ((R + L ^ (n + 1 - i) : ℕ) : ℤ)) (ν : Fin 4) :
      |((L ^ (n + 1 - i) : ℕ) : ℤ) * k ν + v ν| ≤
        ((L ^ (n + 1 - i) * (R + L ^ (n + 1 - i)) + (R + L ^ (n + 1 - i)) : ℕ) : ℤ) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _), Nat.cast_add, Nat.cast_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hk ν) (Int.natCast_nonneg _)) (hv ν)
  have hread (k v : Fin 4 → ℤ) (hk : ∀ ν, |k ν| ≤ ((R + L ^ (n + 1 - i) : ℕ) : ℤ))
      (hv : ∀ ν, |v ν| ≤ ((R + L ^ (n + 1 - i) : ℕ) : ℤ)) (μ : Fin 4) :
      b' (μ, ofs (P.towerTranslationHom n m' i (ofs 0 k)) v) =
        b (μ, ofs (P.towerTranslationHom n m i (ofs a k)) v) := by
    rw [P.ofs_towerTranslationHom_ofs hi, P.ofs_towerTranslationHom_ofs hi]
    simp only [b', ofs, map_zero, zero_add]
    rw [ZMod.piValMinAbs_intCast_of_two_mul_abs_lt fun ν ↦ by have := hb k v hk hv ν; omega]
  have hRr {v : Fin 4 → ℤ} (hv : ∀ ν, |v ν| ≤ (R : ℤ)) (ν : Fin 4) :
      |v ν| ≤ ((R + L ^ (n + 1 - i) : ℕ) : ℤ) := (hv ν).trans (by omega)
  refine sum_site_eq_of_local (r := R + L ^ (n + 1 - i)) (a := a) (a' := 0) (by omega) (by omega)
    (fun k hk ↦ Finset.sum_congr rfl fun d' _ ↦ congrArg₂ _ ?_ ?_) (fun p hp ↦ ?_) fun p hp ↦ ?_
  · rw [hκ, hκ]
    exact congrArg Prod.snd (hread k _ hk (ho d') (μ' d')).symm
  · refine (h.agree (by omega) (by omega) (fun v hv μ ↦ ?_) (fun v hv μ ↦ ?_)
      (fun v hv μ ↦ ?_) d').symm
    · exact congrArg Prod.fst (hread k v hk (hRr hv) μ)
    · rw [P.ofs_towerTranslationHom_ofs hi, P.ofs_towerTranslationHom_ofs hi]
      exact P.towerBondChart_reference_agree hi hc
        (P.single_towerBondChart_reference hi hm a d X) (hb k v hk (hRr hv)) μ
    · rw [P.ofs_towerTranslationHom_ofs hi, P.ofs_towerTranslationHom_ofs hi]
      exact P.towerBondChart_reference_agree hi hc hg (hb k v hk (hRr hv)) μ
  · obtain ⟨d', -, hd'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
    exact h.exists_ofs_eq_of_single_ne_zero (m := m) hi (by omega)
      fun h ↦ hd' (by rw [h, inner_zero_right])
  · obtain ⟨d', -, hd'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
    exact h.exists_ofs_eq_of_single_ne_zero (m := m') hi (by omega)
      fun h ↦ hd' (by rw [h, inner_zero_right])

/-- **The vertices of a local bilinear map paired with a field** (Supplement `S-sec:symbols`,
`S-eq:vertex-symbols`): in a field `b` on the bonds of the level from which the pair `(z, w)` is
read bond by bond by a linear map `φ`, the operators `F(z, w)` are a Bloch vertex family, with
symbols at every pair of labels. -/
theorem IsLevelLocalBilinear.exists_isBlochFibreFamilyAlong
    (h : P.IsLevelLocalBilinear n i c' κ S R) (hi : i ≤ n + 1)
    (hS : ∀ m A A', AnalyticAt ℝ (fun z ↦ S m z A A') 0)
    {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [AddCommGroup E'] [Module ℂ E'] [FiniteDimensional ℂ E'] (eE : RealForm E E')
    (φ : E →L[ℝ] LieSpace G.lieInput_of_compactSpace × LieSpace G.lieInput_of_compactSpace) :
    ∃ s : BlochVertexSymbols (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - i)))) E'
        (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - i)))) 𝔤ᶜ
        (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - i)))) 𝔤ᶜ,
      IsBlochFibreFamilyAlong atTop (fun m ↦ P.towerBondChart n m i hi)
        (fun m ↦ P.towerBondChart n m i hi) (fun m ↦ P.towerBondChart n m i hi)
        (fun m ↦ RealForm.piLp (fun _ : Fin 4 × Site (P.levelSize n m i) ↦ LieSpace.realForm h𝔤) 2)
        (fun m ↦ RealForm.piLp (fun _ : Fin 4 × Site (P.levelSize n m i) ↦ LieSpace.realForm h𝔤) 2)
        (fun m ↦ RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m i) ↦ eE)
        (fun m ↦ Representation.translation ℝ E (Site ((P.chainScales n m).cellNum (n + 1)))
          (Fin 4 × Site (P.levelSize n m i)))
        (fun m ↦ P.levelBondRep n m (.id _) i) (fun m ↦ P.levelBondRep n m (.id _) i)
        (fun m _ b ↦ levelPairingFamily (κ m) (S m) (φ ∘ b)) s := by
  let s := L ^ (n + 1 - i)
  let r := R + s
  have hK := P.tendsto_chainScales_cellNum n (n + 1)
  obtain ⟨m', hc⟩ := (hK.eventually_gt_atTop (2 * (s * r + r + s))).exists
  have hS' : ∀ᶠ m in atTop, IsDecimatedBondLocalStencil (P.towerBondChart n m i hi)
      (P.towerBondChart n m i hi) id (P.towerTranslationHom n m i)
      ZMod.piValMinAbs Prod.fst (fun x ↦ ZMod.piValMinAbs x.2)
      (fun r d' d b ↦ referenceStencilCoeff (P.towerBondChart n m' i hi)
        (P.towerBondChart n m' i hi) (levelPairingFamily (κ m') (S m')) r d' d
          (φ ∘ b)) fun b : Fin 4 × Site (P.levelSize n m i) → E ↦
            levelPairingFamily (κ m) (S m) (φ ∘ b) :=
    (hK.eventually_ge_atTop ((P.chainScales n m').cellNum (n + 1))).mono fun m hm ↦
      (h.isDecimatedBondLocalStencil (m := m) (m' := m') hi (r := r) rfl hc hm).comp_field φ
  have h0 (m : ℕ) : (φ ∘ (0 : Fin 4 × Site (P.levelSize n m i) → E)) = 0 := by
    funext x; exact map_zero φ
  have hφ (l : ℕ) : ContDiffAt ℝ 2 (fun b : Fin 4 × Site (P.levelSize n l i) → E ↦
      levelPairingFamily (κ l) (S l) (φ ∘ b)) 0 := by
    have hd : ContDiff ℝ 2 fun b : Fin 4 × Site (P.levelSize n l i) → E ↦ φ ∘ b :=
      contDiff_pi.2 fun x ↦ φ.contDiff.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ E) x).contDiff
    exact ContDiffAt.comp (g := levelPairingFamily (κ l) (S l))
      (f := fun b : Fin 4 × Site (P.levelSize n l i) → E ↦ φ ∘ b) 0
      (by rw [h0]; exact (analyticAt_levelPairingFamily (hS l)).contDiffAt) hd.contDiffAt
  refine ⟨{ f₀ := 0, g₁ := _, g₁' := _, g₁₀ := _, g₂ := _ }, {
    isComplexification_left := fun m ↦ isComplexification_bondTranslationRep
      (P.towerTranslationHom n m i) _
    isComplexification_right := fun m ↦ isComplexification_bondTranslationRep
      (P.towerTranslationHom n m i) _
    isComplexification_field := fun _ ↦ RealForm.isComplexification_translation _ _ _
    isCovariantNear := hS'.mono fun m hm _ ↦
      IsDecimatedBondLocalStencil.isCovariantNear (.id _) (P.towerTranslationHom n m i) hm 0
    contDiffAt := .of_forall fun m _ ↦ hφ m
    symbol_zero := ?_
    hasBlochVertexSymbols := (P.hasStencilBlochVertexSymbolsAlong_of_reference hi eE _ hS'
      (contDiffAt_referenceStencilCoeff _ _ (hφ m')) _ _).hasBlochVertexFibresAlong }⟩
  · refine (IsTorusSymbolOn.const _ _ _ _ 0).congr (fun m _ _ ↦ ?_) fun _ _ ↦ rfl
    rw [h0, levelPairingFamily_zero, ContinuousLinearMap.toLinearMap_zero, map_zero,
      blochFibre_zero]

end Local

end ZeroCouplingSetting

end CoreLean.WilsonLoop
