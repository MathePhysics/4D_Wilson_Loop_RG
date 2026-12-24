module

public import CoreLean.WilsonLoop.Core.CurrentLatticeSymm
public import CoreLean.WilsonLoop.Core.LieForm
public import CoreLean.WilsonLoop.Core.PolarisationSymmetry
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.PiCongr

@[expose] public section

/-!
# The pull-back of `1`-forms along the symmetries of the lattice

A `1`-form `B` of the lattice (`Form1`, a matrix at each positive bond) at a configuration `V` is
read on the oriented bonds by the rule of Core `def:grid-maps`(iii): `B(b⁻¹) = -Ad_{V(b)}⁻¹ B(b)`
(`orientedForm`).  This is the rule of the tangent vectors: `e^{iB(b)} V(b)` reversed is
`V(b)⁻¹ e^{-iB(b)} = e^{-i Ad_{V(b)}⁻¹ B(b)} V(b)⁻¹`; the current obeys it
(`orientedCurrent_rev`), and so do the fluctuation fields `B` of the unit lattice at the
background `V^{(n)}` and the coarse fields `L Q̃ B` at `M(V^{(n)})`.  A symmetry `h(x) = O x + t`
of the lattice (`LatticeSymm`) pulls the pair `(V, B)` back to `(hV, h^*_V B)`, with
`(hV)(b) = V(hb)` (`AverageHolo.act h.bond`, the pull-back of the configurations) and
`(h^*_V B)(b) = B(hb)` on the oriented bonds (`orientedForm_formPullback`).  On the positive bonds
`h^*_V B` is the weighted permutation `B ∘ h_*` along the action `h_* = LatticeSymm.imageBond` of
`h` on the positive bonds, with the weight `-Ad_{V(h_* b)}⁻¹` at the bonds which `h` reverses
(`LatticeSymm.formPullback_apply`).

For `V` with values in `G` and forms with values in `𝔤` these weights are isometries of `𝔤`
(Core `lem:norms`(iii)), so that the pull-back from the functions on a set of positive bonds to
those on its pre-image is a linear equivalence which preserves the Lebesgue measures
(`LatticeSymm.lieFormPullback`, `LatticeSymm.measurePreserving_lieFormPullback`): the change of
variables `B ↦ h^*_V B` of the Gaussian integrals of [WL] `eq:gaussian-normalisation` under the
symmetries of the lattice (the proof of Core `prop:polarisation`(ii)).

## Main definitions

* `CoreLean.WilsonLoop.orientedForm V B b`: the value of the `1`-form `B` at the oriented bond `b`
  at the configuration `V`.
* `CoreLean.WilsonLoop.LatticeSymm.formPullback h V`: the pull-back `B ↦ h^*_V B`, a `ℂ`-linear map
  of the `1`-forms.
* `CoreLean.WilsonLoop.LatticeSymm.lieFormPullback hG h hV T T' hT`: the same from the functions on
  a set `T` of positive bonds with values in `𝔤` to those on its pre-image `T'`, as a linear
  equivalence.

## Main statements

* `CoreLean.WilsonLoop.orientedForm_rev`: `B(b⁻¹) = -Ad_{V(b)}⁻¹ B(b)` on every oriented bond.
* `CoreLean.WilsonLoop.orientedForm_one`: at the trivial configuration this is the extension
  `orientedVal`, `B(b⁻¹) = -B(b)`, of the proof of `prop:polarisation`(ii).
* `CoreLean.WilsonLoop.LatticeSymm.orientedForm_formPullback`: `(h^*_V B)(b) = B(hb)` on the
  oriented bonds, at the pulled-back configuration.
* `CoreLean.WilsonLoop.orientedCurrent_eq_orientedForm`, `LatticeSymm.current_pullback`: the current
  read on the oriented bonds is `orientedCurrent`, and `J(hU) = h^*_U J(U)` (Core
  `eq:current`, `def:grid-maps`(iii)).
* `CoreLean.WilsonLoop.LatticeSymm.lieForm_lieFormPullback`,
  `LatticeSymm.measurePreserving_lieFormPullback`: the pull-back of the functions with values in
  `𝔤` is the pull-back of their `1`-forms, and it preserves the Lebesgue measure;
  `LatticeSymm.pullbackWeight_proj`: its weights commute with the projection onto `𝔤`.
* `CoreLean.WilsonLoop.LatticeSymm.formPullback_one_apply_val`: at `V = 1` the pull-back of a field
  with values in `𝔤` is the action `LatticeSymm.fieldEquiv` of `h⁻¹`.
* `CoreLean.WilsonLoop.LatticeSymm.act_bond_apply`: the pulled-back configuration on the positive
  bonds.
* `CoreLean.WilsonLoop.PairOn.transport_ofConfig`, `PairOn.transport_ofCurrent`: the transport
  `r_* q` of `def:grid-maps`(iii) of the pair of a configuration on a finite set is the pair of its
  pull-back along `h⁻¹`.

## Implementation notes

* **Conventions.**  The pull-back `(hV)(b) = V(hb)` is upstream's `AverageHolo.act h.bond`, the
  convention of `LatticeSymm.pullback` and of `[WL] lem:lattice-invariance`; the Core's `r_* q` of
  `def:grid-maps`(iii) is the push-forward, the pull-back along `r⁻¹` (`PairOn.transport`, on the
  pairs on a finite set of sites; `PairOn.transport_ofConfig` identifies the two).
* **The configuration** enters only through the weights at the reversed bonds, and the pull-back
  is defined for every configuration; the isometries need its values in `G`.

## References

* Core `def:grid-maps`(iii), `eq:current`, `lem:norms`(iii), the proof of `prop:polarisation`(ii);
  [WL] `eq:gaussian-normalisation`, `lem:lattice-invariance`.
-/

open MeasureTheory

noncomputable section

namespace CoreLean

variable {N n : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace WilsonLoop

open GaugeGroup

/-! ### The `1`-forms on the oriented bonds -/

section Oriented

/-- **The value of a `1`-form at an oriented bond**, at a configuration `V` (Core
`def:grid-maps`(iii)): `B(b) = B_μ(x)` at the positive bond `b = (μ, x)`, and
`B(b) = -Ad_{V(b)} B(b⁻¹) = -Ad_{V(b⁻¹)}⁻¹ B(b⁻¹)` at a negative bond. -/
def orientedForm (V : Config N n) (B : Form1 N n) (b : Bond n) : Mat :=
  if b.pos then B b.dir b.site else -Ad (V.val b) (B b.dir (b.site - unit n b.dir))

@[simp]
theorem orientedForm_mk_true (V : Config N n) (B : Form1 N n) (x : Site n) (μ : Fin 4) :
    orientedForm V B ⟨x, μ, true⟩ = B μ x :=
  rfl

/-- The value at a negative bond: `B(b) = -Ad_{V(b)} B(b⁻¹)`, `b⁻¹ = (μ, x - e_μ)`. -/
theorem orientedForm_mk_false (V : Config N n) (B : Form1 N n) (x : Site n) (μ : Fin 4) :
    orientedForm V B ⟨x, μ, false⟩ = -Ad (V μ (x - unit n μ))⁻¹ (B μ (x - unit n μ)) :=
  rfl

/-- **The rule of the reversed bonds**: `B(b⁻¹) = -Ad_{V(b)}⁻¹ B(b)` on every oriented bond. -/
theorem orientedForm_rev (V : Config N n) (B : Form1 N n) (b : Bond n) :
    orientedForm V B b.rev = -Ad (V.val b)⁻¹ (orientedForm V B b) := by
  obtain ⟨x, μ, _ | _⟩ := b
  · simp only [orientedForm, Bond.rev, Bond.plus, Config.val, Bool.not_false, ↓reduceIte,
      inv_inv, Ad_neg, neg_neg, Bool.false_eq_true]
    rw [← Ad_mul, mul_inv_cancel, Ad_one]
  · simp [orientedForm, Bond.rev, Bond.plus, Config.val]

/-- The value at an oriented bond is linear in the form. -/
theorem orientedForm_add (V : Config N n) (B B' : Form1 N n) (b : Bond n) :
    orientedForm V (B + B') b = orientedForm V B b + orientedForm V B' b := by
  unfold orientedForm
  split_ifs
  · rfl
  · simp only [Pi.add_apply, Ad_add, neg_add]

/-- The value at an oriented bond is homogeneous in the form. -/
theorem orientedForm_smul (V : Config N n) (c : ℂ) (B : Form1 N n) (b : Bond n) :
    orientedForm V (c • B) b = c • orientedForm V B b := by
  unfold orientedForm
  split_ifs
  · rfl
  · simp [Ad_smul]

/-- **At the trivial configuration the rule of the reversed bonds is `B(b⁻¹) = -B(b)`**:
`orientedForm 1` is the extension `orientedVal` of the proof of Core `prop:polarisation`(ii). -/
theorem orientedForm_one (B : Form1 N n) (b : Bond n) :
    orientedForm 1 B b = orientedVal (fun c : Fin 4 × Site n ↦ B c.1 c.2) b := by
  obtain ⟨x, μ, _ | _⟩ := b
  · simp [orientedForm_mk_false, Ad]
  · rfl

/-- At a configuration with values in the stabiliser of `𝔤^c` (for instance in `G`), **the
current read on the oriented bonds is `orientedCurrent`** (Core `eq:current`): at the positive
bonds by `current_eq_orientedCurrent`, and at the negative ones by the rule `orientedCurrent_rev`
of `def:grid-maps`(iii). -/
theorem orientedCurrent_eq_orientedForm [NeZero n] [NeZero N] {G : GaugeGroup N} (a : ℂ)
    (hG : G.LieInput) {U : Config N n} (hU : ∀ μ x, U μ x ∈ G.lieCStabilizer) (b : Bond n) :
    orientedCurrent a hG U b = orientedForm U (current a hG U) b := by
  obtain ⟨x, μ, _ | _⟩ := b
  · have e : (⟨x, μ, false⟩ : Bond n) = (⟨x - unit n μ, μ, true⟩ : Bond n).rev := by
      simp [Bond.rev, Bond.plus]
    rw [e, orientedCurrent_rev a hG hU, orientedForm_rev, orientedForm_mk_true,
      current_eq_orientedCurrent a hG hU]
  · rw [orientedForm_mk_true, current_eq_orientedCurrent a hG hU]

end Oriented

/-! ### The pull-back of the `1`-forms -/

namespace LatticeSymm

variable (h : LatticeSymm n)

/-- **The pull-back `h^*_V B` of a `1`-form along a symmetry of the lattice**, at the configuration
`V` (Core `def:grid-maps`(iii), read along `h⁻¹`): `(h^*_V B)_μ(x) = B(h⟨x, x + e_μ⟩)`, the value
at the oriented bond `h⟨x, x + e_μ⟩` read by `orientedForm`.  It is the form of the pulled-back
configuration `(hV)(b) = V(hb)` (`AverageHolo.act h.bond`) whose values on all the oriented bonds
are those of `B` at the images (`orientedForm_formPullback`). -/
def formPullback (V : Config N n) : Form1 N n →ₗ[ℂ] Form1 N n where
  toFun B μ x := orientedForm V B (h.bond ⟨x, μ, true⟩)
  map_add' B B' := by
    funext μ x
    exact orientedForm_add V B B' _
  map_smul' c B := by
    funext μ x
    exact orientedForm_smul V c B _

theorem formPullback_apply_eq_orientedForm (V : Config N n) (B : Form1 N n) (μ : Fin 4)
    (x : Site n) : h.formPullback V B μ x = orientedForm V B (h.bond ⟨x, μ, true⟩) :=
  rfl

/-- **The pull-back on the positive bonds** is the weighted permutation along the action
`h_* = imageBond` of `h` on the positive bonds: `(h^*_V B)(b) = B(h_* b)` where `h` keeps the
orientation (`ε_μ = 1`), and `-Ad_{V(h_* b)}⁻¹ B(h_* b)` where it reverses it. -/
theorem formPullback_apply (V : Config N n) (B : Form1 N n) (b : Fin 4 × Site n) :
    h.formPullback V B b.1 b.2 = if h.sign b.1 then B (h.imageBond b).1 (h.imageBond b).2 else
      -Ad (V (h.imageBond b).1 (h.imageBond b).2)⁻¹ (B (h.imageBond b).1 (h.imageBond b).2) := by
  rw [formPullback_apply_eq_orientedForm, h.imageBond_eq_posCoord_bond]
  by_cases hs : h.sign b.1
  · simp [bond, hs, orientedForm, Bond.posCoord]
  · simp [bond, hs, orientedForm, Bond.posCoord, Config.val]

/-- **`(h^*_V B)(b) = B(hb)` on every oriented bond**, the form `h^*_V B` being read at the
pulled-back configuration `hV`: at the reversed bonds both sides obey the rule
`B(b⁻¹) = -Ad_{V(b)}⁻¹ B(b)` (`orientedForm_rev`). -/
theorem orientedForm_formPullback [NeZero n] (V : Config N n) (B : Form1 N n) (b : Bond n) :
    orientedForm (AverageHolo.act h.bond V) (h.formPullback V B) b =
      orientedForm V B (h.bond b) := by
  obtain ⟨x, μ, _ | _⟩ := b
  · have e : (⟨x, μ, false⟩ : Bond n) = (⟨x - unit n μ, μ, true⟩ : Bond n).rev := by
      simp [Bond.rev, Bond.plus]
    rw [e, orientedForm_rev, AverageHolo.act_val h.bond_rev, orientedForm_mk_true,
      formPullback_apply_eq_orientedForm, h.bond_rev, orientedForm_rev]
  · rfl

variable {G : GaugeGroup N}

/-- **The current is covariant under the symmetries of the lattice**: `J(hV) = h^*_V J(V)` for a
gauge field `V` with values in `G` (Core `eq:current`, `def:grid-maps`(iii), the proof of
`prop:polarisation`(ii); `orientedCurrent_pullback`). -/
theorem current_pullback [NeZero n] [NeZero N] (a : ℂ) (hG : G.LieInput) (V : GField G n) :
    current a hG (h.pullback V).toConfig = h.formPullback V.toConfig (current a hG V.toConfig) := by
  have hst : ∀ W : GField G n, ∀ μ x, W.toConfig μ x ∈ G.lieCStabilizer := fun W μ x ↦
    carrier_le_lieCStabilizer (W μ x).2
  funext μ x
  rw [current_eq_orientedCurrent a hG (hst _), orientedCurrent_pullback,
    orientedCurrent_eq_orientedForm a hG (hst _)]
  rfl

/-- **`J(hU) = h^*_U J(U)`** for a configuration `U` with values in `G` (`current_pullback`). -/
theorem current_act [NeZero n] [NeZero N] (a : ℂ) (hG : G.LieInput) {U : Config N n}
    (hU : LatticeKappa.IsGField G U) :
    current a hG (AverageHolo.act h.bond U) = h.formPullback U (current a hG U) :=
  h.current_pullback a hG (GField.ofConfig U hU)

/-- **At the trivial configuration the pull-back of a field with values in `𝔤` is the action of
`h⁻¹` on the fields** (`LatticeSymm.fieldEquiv`, the proof of Core `prop:polarisation`(ii)): for
`B` with values in `𝔤`, read as a `1`-form through the coercion `LieSpace.val`,
`h^*_1 B = h⁻¹ B`.  At `V = 1` the rule of the reversed bonds is `B(b⁻¹) = -B(b)`
(`orientedForm_one`), the convention of `fieldEquiv`. -/
theorem formPullback_one_apply_val [NeZero n] (hG : G.LieInput) (B : Fin 4 × Site n → LieSpace hG)
    (μ : Fin 4) (x : Site n) :
    h.formPullback 1 (fun ν y ↦ LieSpace.val (B (ν, y))) μ x =
      LieSpace.val (h⁻¹.fieldEquiv (LieSpace hG) B (μ, x)) := by
  rw [formPullback_apply_eq_orientedForm, orientedForm_one,
    ← orientedVal_mk_true (h⁻¹.fieldEquiv (LieSpace hG) B) x μ, ← h.inv_bond_bond ⟨x, μ, true⟩,
    orientedVal_fieldEquiv_bond, map_orientedVal, h.bond_inv_bond]

/-- **The pulled-back configuration on the positive bonds**: `(hV)(b) = V(h_* b)` where `h` keeps
the orientation of `b`, and `V(h_* b)⁻¹` where it reverses it, `h_* = imageBond`. -/
theorem act_bond_apply (V : Config N n) (b : Fin 4 × Site n) :
    AverageHolo.act h.bond V b.1 b.2 = if h.sign b.1 then V (h.imageBond b).1 (h.imageBond b).2
      else (V (h.imageBond b).1 (h.imageBond b).2)⁻¹ := by
  change V.val (h.bond ⟨b.2, b.1, true⟩) = _
  rw [h.imageBond_eq_posCoord_bond]
  by_cases hs : h.sign b.1 <;> simp [bond, hs, Config.val, Bond.posCoord]

-- `imageBond_inv` and `preBond_inv` belong in `Core/LatticeTransport.lean`, next to
-- `bondPerm_inv`; they stay here only to avoid rebuilding its downstream modules.

/-- The action of `h⁻¹` on the positive bonds is the pre-image under `h`. -/
@[simp]
theorem imageBond_inv (b : Fin 4 × Site n) : h⁻¹.imageBond b = h.preBond b := by
  rw [← bondPerm_apply, bondPerm_inv]
  rfl

/-- The pre-image of a positive bond under `h⁻¹` is its image under `h`. -/
@[simp]
theorem preBond_inv (b : Fin 4 × Site n) : h⁻¹.preBond b = h.imageBond b := by
  rw [← bondPerm_symm_apply, bondPerm_inv]
  rfl

end LatticeSymm

/-! ### The transport of the pairs -/

namespace PairOn

variable [NeZero n] {X Y : Finset (Site n)} (h : LatticeSymm n) (hY : Y = X.image h.site)

/-- **The transport of the pair of a configuration is the pair of its pull-back along `h⁻¹`**
(Core `def:grid-maps`(iii)): the transport `r_* q` of the restriction to the bonds of `X` of a
pair `(U, J)` of the torus is the restriction to the bonds of `Y = h(X)` of
`(h⁻¹ U, (h⁻¹)^*_U J)` (`AverageHolo.act`, `LatticeSymm.formPullback`).  The transport of a pair on
a finite set is the push-forward, the pull-back along `h⁻¹` on the whole lattice. -/
theorem transport_ofConfig (U : Config N n) (J : Form1 N n) :
    (ofConfig X U J).transport h hY =
      ofConfig Y (AverageHolo.act h⁻¹.bond U) (h⁻¹.formPullback U J) := by
  ext b : 2
  · rw [transport_U, ofConfig_U, ofConfig_U, h⁻¹.act_bond_apply U b.1, LatticeSymm.imageBond_inv,
      LatticeSymm.sign_inv]
    rfl
  · rw [transport_J, ofConfig_J, ofConfig_J, h⁻¹.formPullback_apply U J b.1,
      LatticeSymm.imageBond_inv, LatticeSymm.sign_inv]
    rfl

/-- **The transport of the pair of a configuration with its current is the pair of the pull-back
along `h⁻¹`** (Core `def:grid-maps`(iii), `eq:current`), for a configuration with values in `G`:
`r_*(U|_X, J(U)|_X) = (h⁻¹U|_Y, J(h⁻¹U)|_Y)` (`transport_ofConfig`, `LatticeSymm.current_act`). -/
theorem transport_ofCurrent [NeZero N] {G : GaugeGroup N} (a : ℂ) (hG : G.LieInput)
    {U : Config N n} (hU : LatticeKappa.IsGField G U) :
    (ofCurrent a hG X U).transport h hY = ofCurrent a hG Y (AverageHolo.act h⁻¹.bond U) := by
  rw [ofCurrent, transport_ofConfig, ofCurrent, h⁻¹.current_act a hG hU]

end PairOn

/-! ### The pull-back of the functions with values in `𝔤` -/

namespace LatticeSymm

variable {G : GaugeGroup N} (hG : G.LieInput) (h : LatticeSymm n) {V : Config N n}
  (hV : LatticeKappa.IsGField G V) (T T' : Finset (Fin 4 × Site n))
  (hT : ∀ b, h.imageBond b ∈ T ↔ b ∈ T')

/-- **The action `h_*` of `h` on the positive bonds, from the pre-image `T'` of a set `T` of
positive bonds to `T`** (`imageBond`). -/
def bondPermOn : T' ≃ T :=
  h.bondPerm.subtypeEquiv fun b ↦ (hT b).symm

@[simp]
theorem coe_bondPermOn_apply (b : T') :
    (h.bondPermOn T T' hT b : Fin 4 × Site n) = h.imageBond b :=
  rfl

include hV in
/-- The weight of the pull-back at a positive bond `b`: the identity if `h` keeps its orientation,
and `-Ad_{V(h_* b)}⁻¹` if it reverses it, an isometry of `𝔤` (Core `lem:norms`(iii)). -/
def pullbackWeight (b : Fin 4 × Site n) : LieSpace hG ≃ₗᵢ[ℝ] LieSpace hG :=
  if h.sign b.1 then LinearIsometryEquiv.refl ℝ _ else
    (LieSpace.adIsometry hG (G.carrier.inv_mem (hV (h.imageBond b).1 (h.imageBond b).2))).trans
      (LinearIsometryEquiv.neg ℝ)

theorem val_pullbackWeight (b : Fin 4 × Site n) (X : LieSpace hG) :
    LieSpace.val (h.pullbackWeight hG hV b X) = if h.sign b.1 then LieSpace.val X else
      -Ad (V (h.imageBond b).1 (h.imageBond b).2)⁻¹ (LieSpace.val X) := by
  unfold pullbackWeight
  split_ifs
  · rfl
  · rfl

/-- The weights commute with the orthogonal projection onto `𝔤` (`LieSpace.proj_Ad`):
`w_b(proj X) = proj X` if `h` keeps the orientation of `b`, and `proj(-Ad_{V(h_* b)}⁻¹ X)` if it
reverses it. -/
theorem pullbackWeight_proj (b : Fin 4 × Site n) (X : Mat) :
    h.pullbackWeight hG hV b (LieSpace.proj hG X) = LieSpace.proj hG
      (if h.sign b.1 then X else -Ad (V (h.imageBond b).1 (h.imageBond b).2)⁻¹ X) := by
  unfold pullbackWeight
  split_ifs
  · rfl
  · rw [map_neg, LieSpace.proj_Ad]
    rfl

/-- **The pull-back `B ↦ h^*_V B` of the functions with values in `𝔤`**, from those on a set `T`
of positive bonds to those on its pre-image `T'` under `h_*`, `V` having its values in `G`:
`(h^*_V B)(b) = B(h_* b)` where `h` keeps the orientation of `b`, and `-Ad_{V(h_* b)}⁻¹ B(h_* b)`
where it reverses it (Core `def:grid-maps`(iii)): the weighted permutation
(`LinearEquiv.piCongr'`) along `h_*⁻¹` with the weights `LatticeSymm.pullbackWeight`.  It is
the pull-back of the `1`-forms (`lieForm_lieFormPullback`) and it preserves the Lebesgue measure
(`measurePreserving_lieFormPullback`, `LinearIsometryEquiv.volume_preserving_piCongr'`).  The
two sets are given separately, related by `hT`, so that `T` and `T'` may be sets which are equal
without being so by definition. -/
def lieFormPullback : (T → LieSpace hG) ≃ₗ[ℝ] (T' → LieSpace hG) :=
  LinearEquiv.piCongr' (h.bondPermOn T T' hT).symm fun b ↦
    (h.pullbackWeight hG hV b).toLinearEquiv

variable {hG h hV T T' hT}

theorem lieFormPullback_apply (B : T → LieSpace hG) (b : T') :
    h.lieFormPullback hG hV T T' hT B b = h.pullbackWeight hG hV b (B (h.bondPermOn T T' hT b)) :=
  rfl

/-- **The pull-back of the functions with values in `𝔤` is that of their `1`-forms**:
`lieForm (h^*_V B) = h^*_V (lieForm B)`. -/
theorem lieForm_lieFormPullback (B : T → LieSpace hG) :
    lieForm hG T' (h.lieFormPullback hG hV T T' hT B) = h.formPullback V (lieForm hG T B) := by
  funext μ x
  have e := h.formPullback_apply V (lieForm hG T B) (μ, x)
  dsimp only at e
  rw [e]
  by_cases hb : (μ, x) ∈ T'
  · have e' : lieForm hG T B (h.imageBond (μ, x)).1 (h.imageBond (μ, x)).2 =
        LieSpace.val (B (h.bondPermOn T T' hT ⟨(μ, x), hb⟩)) :=
      lieForm_apply_of_mem B ((hT (μ, x)).2 hb)
    rw [e', lieForm_apply_of_mem _ hb, lieFormPullback_apply]
    exact h.val_pullbackWeight hG hV (μ, x) _
  · have e' : lieForm hG T B (h.imageBond (μ, x)).1 (h.imageBond (μ, x)).2 = 0 :=
      lieForm_apply_of_notMem B fun h' ↦ hb ((hT _).1 h')
    rw [e', lieForm_apply_of_notMem _ hb]
    simp [Ad]

variable (hG h hV T T' hT) in
/-- **The pull-back preserves the Lebesgue measures** of the functions with values in `𝔤`: it
permutes the bonds and acts at each bond by an isometry of `𝔤` (Core `lem:norms`(iii)). -/
theorem measurePreserving_lieFormPullback :
    MeasurePreserving (h.lieFormPullback hG hV T T' hT) volume volume :=
  LinearIsometryEquiv.volume_preserving_piCongr' _ _

end LatticeSymm

end WilsonLoop

end CoreLean
