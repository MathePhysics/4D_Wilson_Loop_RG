module

public import CoreLean.WilsonLoop.Core.VariationalCovariance
public import CoreLean.WilsonLoop.ForMathlib.Data.Set.Piecewise
public import CoreLean.WilsonLoop.ForMathlib.Logic.Function.DependsOn
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The data as a function on the bonds of all the scales, and the functions which read some of them

The data `V = (V_i)_i` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:regular-data`)
are fields on the bonds of all the lattices `T^{(i)}` (`CoreLean.WilsonLoop.Data`).  Seen as one
function on the bonds of all the scales (`Data.toBond`), a function `F` of the data *reads the
bonds of `B` only* if it takes the same value at two data which agree on `B`
(`CoreLean.WilsonLoop.Data.DependsOnBonds`); this is Mathlib's `DependsOn` through that
identification (`Data.dependsOnBonds_iff_dependsOn_comp_ofBond`).  The locality statements of the
Core are of this kind: the measure of the box of a component reads the field in it
(`def:box-weight`(ii)), the groups of different components act on different bonds (the proof of
`lem:r-decomposition`), and the minimiser on a union of cells reads the data in it
(`thm:minimiser`, `lem:average`(ii); `Core/DataLocality.lean`).

## Main definitions

* `CoreLean.WilsonLoop.Scales.Bond`: the bonds of all the scales;
  `Scales.bondsUpTo n W`: those of the scales `i ≤ n` with both end-centres in `W`;
  `Scales.bondsFrom n`: all those of the scales `i ≥ n`;
  `Scales.bondSet B`: the bonds of a family `B` of sets of bonds, one for each scale `i ≤ k`, as
  `Data.piecewise` takes them.
* `CoreLean.WilsonLoop.Data.toBond`, `Data.ofBond`, `Data.bondEquiv`: the data as a function on the
  bonds of all the scales.
* `CoreLean.WilsonLoop.Data.EqOnBondsUpTo n W`: data which agree up to the order `n` on the bonds
  in `W`, the agreement on `Scales.bondsUpTo n W`; `Data.eqOnBondsUpTo_iff`: order by order;
  `Data.EqOnBondsUpTo.apply_eq`: at a bond; `Data.dependsOnBonds_bondsUpTo_iff`: reading
  `bondsUpTo n W` only is respecting it.
* `CoreLean.WilsonLoop.Data.DependsOnBonds F B`: `F` reads the data on the bonds of `B` only.

## Main statements

* `Data.dependsOnBonds_iff_dependsOn_comp_ofBond`: `Data.DependsOnBonds F B` is Mathlib's
  `DependsOn (F ∘ Data.ofBond) B`.
* The closure of `Data.DependsOnBonds` under `mono`, constants, `comp`, `comp₂`, products and sums,
  finite products and sums, families over a parameter (`Data.dependsOnBonds_pi`), integrals over a
  parameter (`Data.dependsOnBonds_integral`), definitions by cases (`Data.DependsOnBonds.ite`) and
  precomposition with a map of data (`Data.DependsOnBonds.comp_data`,
  `Data.DependsOnBonds.comp_gauge`); the general facts are those of Mathlib's `DependsOn`
  (`ForMathlib/Logic/Function/DependsOn.lean`), carried over by the bridge.
* `Data.toBond_piecewise`, `Data.piecewise_eqOn_bondSet`, `Data.piecewise_eqOn_compl_bondSet`,
  `Data.eqOn_piecewise`, `Data.dependsOnBonds_piecewise`, `Data.DependsOnBonds.apply_piecewise`:
  data pieced together
  (`Data.piecewise`) are the first data on the pieced bonds and the second elsewhere.
* `Data.gauge_apply_eq_self`, `Data.eqOn_gauge_of_forall`, `Data.eqOn_gauge_bondsUpTo`: a gauge
  transformation fixes the data on the bonds at both of whose end-centres it is `1`;
  `Data.gauge_apply_of_notMem_bondsMeeting`: one which is `1` off `Y` fixes them on the bonds with
  no end in `Y`;
  `Data.eqOn_gauge_iff`: agreement on any set of bonds survives a common gauge transformation.

## Implementation notes

* **Why a predicate of its own.**  `Data G S` is curried three times, and the type of the sites of
  the scale `i` depends on `i`; Mathlib's `DependsOn` reaches it through the uncurrying
  `Data.toBond` only.  Since `Data G S` is itself a Π-type over the scales, Mathlib's
  `DependsOn F (s : Set ℕ)` already means "`F` reads the scales in `s`"; hence the name
  `DependsOnBonds`.  It is stated with `Set.EqOn V.toBond V'.toBond B`, so the whole API of
  `Set.EqOn` (`mono`, `union`, `symm`, `trans`) applies to the agreement.
* `Data.EqOnBondsUpTo` is defined as the agreement `Set.EqOn V.toBond V'.toBond` on
  `Scales.bondsUpTo n W`, so that it has one encoding with the predicate; its form order by order
  is `Data.eqOnBondsUpTo_iff`.

## References

* Core, `def:regular-data`, `lem:stage-invariance`, `lem:r-decomposition`.
-/

@[expose] public section

open Finset MeasureTheory

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

/-! ### The bonds of all the scales -/

namespace Scales

variable (S : Scales)

/-- **The bonds of all the scales**: a positive bond `(μ, y)` of the lattice `T^{(i)}`, from `y` to
`y + e_μ`, together with its scale `i`.  Unlike upstream's `CoreLean.Bond n`, an oriented bond of
one lattice, it carries no orientation (the data are given on the positive bonds) and ranges over
the lattices of all the scales. -/
abbrev Bond : Type := Σ i, Fin 4 × Site (S.cellNum i)

/-- **The bonds of the scales `i ≤ n` with both end-centres in `W`**: the bonds on which data which
agree up to the order `n` on the bonds in `W` agree (`Data.EqOnBondsUpTo`). -/
def bondsUpTo (n : ℕ) (W : Finset (Site S.size)) : Set S.Bond :=
  {b | ∃ hi : b.1 ≤ S.k, b.1 ≤ n ∧ b.2 ∈ bondsIn ((S.cells b.1 hi).pointsIn W)}

/-- **All the bonds of the scales `i ≥ n`.** -/
def bondsFrom (n : ℕ) : Set S.Bond := {b | n ≤ b.1}

/-- **The bonds of a family `B` of sets of bonds of the scales `i ≤ k`**, the form in which
`Data.piecewise` takes them. -/
def bondSet (B : ∀ i, i ≤ S.k → Finset (Fin 4 × Site (S.cellNum i))) : Set S.Bond :=
  {b | ∃ hi : b.1 ≤ S.k, b.2 ∈ B b.1 hi}

variable {S} {n n' : ℕ} {W W' : Finset (Site S.size)}

/-- A bond lies in `bondsUpTo n W` iff its scale is at most `n` and the centres of the cells of
its two ends lie in `W`. -/
theorem mem_bondsUpTo {b : S.Bond} :
    b ∈ S.bondsUpTo n W ↔ ∃ hi : b.1 ≤ S.k, b.1 ≤ n ∧ (S.cells b.1 hi).centre b.2.2 ∈ W ∧
      (S.cells b.1 hi).centre (b.2.2 + unit _ b.2.1) ∈ W :=
  exists_congr fun _ ↦ and_congr_right' <|
    mem_bondsIn.trans (and_congr CubeGrid.mem_pointsIn CubeGrid.mem_pointsIn)

/-- A bond lies in `bondsUpTo n W` iff its scale is at most `n` and it is a bond within `W` of its
lattice. -/
theorem mem_bondsUpTo_iff_mem_bondsWithin {b : S.Bond} :
    b ∈ S.bondsUpTo n W ↔ ∃ hi : b.1 ≤ S.k, b.1 ≤ n ∧ b.2 ∈ S.bondsWithin b.1 hi W :=
  mem_bondsUpTo.trans <| exists_congr fun _ ↦ and_congr_right' mem_bondsWithin.symm

/-- A bond of `T^{(i)}`, `i ≤ n`, within `W` (`Scales.bondsWithin`) lies in `bondsUpTo n W`. -/
theorem mk_mem_bondsUpTo {i : ℕ} {hi : i ≤ S.k} (hin : i ≤ n) {b : Fin 4 × Site (S.cellNum i)}
    (hb : b ∈ S.bondsWithin i hi W) : (⟨i, b⟩ : S.Bond) ∈ S.bondsUpTo n W :=
  mem_bondsUpTo_iff_mem_bondsWithin.2 ⟨hi, hin, hb⟩

@[simp]
theorem mem_bondsFrom {b : S.Bond} : b ∈ S.bondsFrom n ↔ n ≤ b.1 := Iff.rfl

theorem mem_bondSet {B : ∀ i, i ≤ S.k → Finset (Fin 4 × Site (S.cellNum i))} {b : S.Bond} :
    b ∈ S.bondSet B ↔ ∃ hi : b.1 ≤ S.k, b.2 ∈ B b.1 hi := Iff.rfl

theorem bondsUpTo_mono (hn : n ≤ n') (hW : W ⊆ W') : S.bondsUpTo n W ⊆ S.bondsUpTo n' W' :=
  fun _ ⟨hi, hin, hb⟩ ↦ ⟨hi, hin.trans hn, bondsIn_mono (CubeGrid.pointsIn_mono hW) hb⟩

theorem bondsFrom_anti (h : n ≤ n') : S.bondsFrom n' ⊆ S.bondsFrom n :=
  fun _ hb ↦ h.trans hb

theorem bondSet_mono {B B' : ∀ i, i ≤ S.k → Finset (Fin 4 × Site (S.cellNum i))}
    (h : ∀ i hi, B i hi ⊆ B' i hi) : S.bondSet B ⊆ S.bondSet B' :=
  fun _ ⟨hi, hb⟩ ↦ ⟨hi, h _ hi hb⟩

end Scales

/-! ### The data as a function on the bonds -/

namespace Data

variable {G : GaugeGroup N} {S : Scales} {α β γ : Type*}

/-- **The data as a function on the bonds of all the scales.** -/
def toBond (V : Data G S) : S.Bond → G.carrier := fun b ↦ V b.1 b.2.1 b.2.2

/-- **A function on the bonds of all the scales as data.** -/
def ofBond (f : S.Bond → G.carrier) : Data G S := fun i μ y ↦ f ⟨i, μ, y⟩

@[simp]
theorem toBond_apply (V : Data G S) (b : S.Bond) : V.toBond b = V b.1 b.2.1 b.2.2 := rfl

@[simp]
theorem ofBond_apply (f : S.Bond → G.carrier) (i : ℕ) (μ : Fin 4) (y : Site (S.cellNum i)) :
    ofBond f i μ y = f ⟨i, μ, y⟩ := rfl

@[simp]
theorem ofBond_toBond (V : Data G S) : ofBond V.toBond = V := rfl

@[simp]
theorem toBond_ofBond (f : S.Bond → G.carrier) : (ofBond f).toBond = f := rfl

variable (G S) in
/-- **The data are the functions on the bonds of all the scales.** -/
@[simps]
def bondEquiv : Data G S ≃ (S.Bond → G.carrier) where
  toFun := toBond
  invFun := ofBond
  left_inv _ := rfl
  right_inv _ := rfl

theorem toBond_injective : Function.Injective (toBond (G := G) (S := S)) :=
  (bondEquiv G S).injective

/-- The gauge transform at a bond of a scale `i ≤ k` is the transform of the field `V_i` by the
values at the centres of the cells. -/
@[simp]
theorem toBond_gauge_of_le (V : Data G S) (w : Site S.size → G.carrier) {b : S.Bond}
    (hi : b.1 ≤ S.k) :
    (V.gauge w).toBond b = (V b.1).gauge (fun y ↦ w ((S.cells b.1 hi).centre y)) b.2.1 b.2.2 := by
  rw [toBond_apply, gauge_apply_of_le _ _ hi]

/-- The gauge transform does not move the bonds of the scales `i > k`. -/
@[simp]
theorem toBond_gauge_of_not_le (V : Data G S) (w : Site S.size → G.carrier) {b : S.Bond}
    (hi : ¬b.1 ≤ S.k) : (V.gauge w).toBond b = V.toBond b := by
  rw [toBond_apply, gauge_apply_of_not_le _ _ hi, toBond_apply]

/-! ### Data which agree up to an order on the bonds in a set -/

section EqOnBondsUpTo

variable {n : ℕ} {W : Finset (Site S.size)} {V V' V'' : Data G S}

variable (n W) in
/-- **Data which agree up to the order `n` on the bonds in `W`**: they agree on the bonds
`Scales.bondsUpTo n W` of the scales `i ≤ n` with both end-centres in `W`, that is, for every
`i ≤ n` the data `V_i` and `V'_i` agree on the bonds of `T^{(i)}` with both ends at centres of
cells in `W` (`Data.eqOnBondsUpTo_iff`).  It is a `Set.EqOn`, so its whole API applies
(`h.mono`, `h.union`, …); `Scales.bondsUpTo_mono` gives the smaller orders and sets.  On a union
`W` of cells of `T^{(n)}` which contains `Ω₁`, for a sequence with `Ω_{n+1} = ∅`, the minimiser in
the axial gauge on `W` reads the data only there (`Data.EqOnBondsUpTo.axialMinimiser_eq`). -/
def EqOnBondsUpTo (V V' : Data G S) : Prop :=
  Set.EqOn V.toBond V'.toBond (S.bondsUpTo n W)

/-- **Agreement up to the order `n` on the bonds in `W`, order by order**: for every `i ≤ n`, `V_i`
and `V'_i` agree on the bonds of `T^{(i)}` with both ends at centres of cells in `W`. -/
theorem eqOnBondsUpTo_iff : V.EqOnBondsUpTo n W V' ↔ ∀ i (hi : i ≤ S.k), i ≤ n →
    EqOnBondsIn (n := S.cellNum i) ((S.cells i hi).pointsIn W) (V i) (V' i) :=
  ⟨fun h i hi hin b hb ↦ h (x := ⟨i, b⟩) ⟨hi, hin, hb⟩,
    fun h b ⟨hi, hin, hb⟩ ↦ h b.1 hi hin b.2 hb⟩

namespace EqOnBondsUpTo

/-- Data which agree up to the order `n` on the bonds in `W` agree at every order `i ≤ n` on the
bonds of `T^{(i)}` in `W`. -/
theorem eqOnBondsIn (h : V.EqOnBondsUpTo n W V') {i : ℕ} (hi : i ≤ S.k) (hin : i ≤ n) :
    EqOnBondsIn (n := S.cellNum i) ((S.cells i hi).pointsIn W) (V i) (V' i) :=
  eqOnBondsUpTo_iff.1 h i hi hin

/-- **Data which agree up to the order `n` on the bonds in `W` agree at the bonds within `W` of the
scales `i ≤ n`** (`Scales.bondsWithin`). -/
theorem apply_eq (h : V.EqOnBondsUpTo n W V') {i : ℕ} {hi : i ≤ S.k} (hin : i ≤ n)
    {b : Fin 4 × Site (S.cellNum i)} (hb : b ∈ S.bondsWithin i hi W) : V i b.1 b.2 = V' i b.1 b.2 :=
  h (Scales.mk_mem_bondsUpTo hin hb)

variable (n W V) in
/-- Data agree with themselves up to every order on the bonds in every set. -/
@[refl]
theorem refl : V.EqOnBondsUpTo n W V := Set.eqOn_refl _ _

/-- Agreement up to an order on the bonds in a set is symmetric. -/
@[symm]
theorem symm (h : V.EqOnBondsUpTo n W V') : V'.EqOnBondsUpTo n W V :=
  Set.EqOn.symm h

/-- Agreement up to an order on the bonds in a set is transitive. -/
theorem trans (h : V.EqOnBondsUpTo n W V') (h' : V'.EqOnBondsUpTo n W V'') :
    V.EqOnBondsUpTo n W V'' :=
  Set.EqOn.trans h h'

end EqOnBondsUpTo

end EqOnBondsUpTo

/-! ### The predicate -/

/-- **`F` reads the data on the bonds of `B` only**: it takes the same value at two data which agree
on `B`.  This is Mathlib's `DependsOn` for the data as a function on the bonds
(`Data.dependsOnBonds_iff_dependsOn_comp_ofBond`). -/
def DependsOnBonds (F : Data G S → α) (B : Set S.Bond) : Prop :=
  ∀ ⦃V V' : Data G S⦄, Set.EqOn V.toBond V'.toBond B → F V = F V'

variable {F F' : Data G S → α} {B B' : Set S.Bond}

/-- **A function reads `bondsUpTo n W` only iff it takes the same value at data which agree up to
the order `n` on the bonds in `W`**, by definition. -/
theorem dependsOnBonds_bondsUpTo_iff {n : ℕ} {W : Finset (Site S.size)} :
    DependsOnBonds F (S.bondsUpTo n W) ↔ ∀ ⦃V V'⦄, V.EqOnBondsUpTo n W V' → F V = F V' :=
  Iff.rfl

/-- **`Data.DependsOnBonds` is Mathlib's `DependsOn`** for the data as a function on the bonds. -/
theorem dependsOnBonds_iff_dependsOn_comp_ofBond :
    DependsOnBonds F B ↔ DependsOn (F ∘ ofBond) B :=
  ⟨fun h _ _ hxy ↦ h hxy, fun h _ _ hVV' ↦ h hVV'⟩

alias ⟨DependsOnBonds.dependsOn_comp_ofBond, DependsOnBonds.of_dependsOn_comp_ofBond⟩ :=
  dependsOnBonds_iff_dependsOn_comp_ofBond

/-- Every function reads all the bonds. -/
theorem dependsOnBonds_univ (F : Data G S → α) : DependsOnBonds F Set.univ :=
  .of_dependsOn_comp_ofBond (dependsOn_univ _)

/-- A constant reads no bond. -/
theorem dependsOnBonds_const (a : α) : DependsOnBonds (fun _ : Data G S ↦ a) B :=
  fun _ _ _ ↦ rfl

/-- **The field `V_i` of one scale reads the bonds of that scale only.** -/
theorem dependsOnBonds_apply (i : ℕ) : DependsOnBonds (fun V : Data G S ↦ V i) {b | b.1 = i} :=
  fun _ _ h ↦ funext₂ fun μ y ↦ h (x := ⟨i, μ, y⟩) rfl

/-- A function which reads `B` only reads every larger set only. -/
theorem DependsOnBonds.mono (hF : DependsOnBonds F B) (h : B ⊆ B') : DependsOnBonds F B' :=
  .of_dependsOn_comp_ofBond (hF.dependsOn_comp_ofBond.mono h)

/-- A function of a function which reads `B` only reads `B` only. -/
theorem DependsOnBonds.comp (hF : DependsOnBonds F B) (k : α → β) :
    DependsOnBonds (fun V ↦ k (F V)) B :=
  .of_dependsOn_comp_ofBond (hF.dependsOn_comp_ofBond.comp k)

/-- A function of two functions which read `B` only reads `B` only. -/
theorem DependsOnBonds.comp₂ {F' : Data G S → β} (hF : DependsOnBonds F B)
    (hF' : DependsOnBonds F' B) (op : α → β → γ) : DependsOnBonds (fun V ↦ op (F V) (F' V)) B :=
  .of_dependsOn_comp_ofBond (hF.dependsOn_comp_ofBond.comp₂ hF'.dependsOn_comp_ofBond op)

theorem DependsOnBonds.mul [Mul α] (hF : DependsOnBonds F B) (hF' : DependsOnBonds F' B) :
    DependsOnBonds (fun V ↦ F V * F' V) B :=
  .of_dependsOn_comp_ofBond (hF.dependsOn_comp_ofBond.mul hF'.dependsOn_comp_ofBond)

theorem DependsOnBonds.add [Add α] (hF : DependsOnBonds F B) (hF' : DependsOnBonds F' B) :
    DependsOnBonds (fun V ↦ F V + F' V) B :=
  .of_dependsOn_comp_ofBond (hF.dependsOn_comp_ofBond.add hF'.dependsOn_comp_ofBond)

/- `to_additive` cannot translate the `Data` versions: the translated terms do not typecheck at the
matrix group `G.carrier` (`Matrix.semiring.toMonoid` against `AddUnits`), so the additive twins are
written out. -/

theorem dependsOnBonds_finsetProd [CommMonoid α] {ι : Type*} (s : Finset ι)
    {F : ι → Data G S → α} (hF : ∀ i ∈ s, DependsOnBonds (F i) B) :
    DependsOnBonds (fun V ↦ ∏ i ∈ s, F i V) B :=
  .of_dependsOn_comp_ofBond <|
    dependsOn_finsetProd (f := fun i ↦ F i ∘ ofBond) s fun i hi ↦ (hF i hi).dependsOn_comp_ofBond

theorem dependsOnBonds_finsetSum [AddCommMonoid α] {ι : Type*} (s : Finset ι)
    {F : ι → Data G S → α} (hF : ∀ i ∈ s, DependsOnBonds (F i) B) :
    DependsOnBonds (fun V ↦ ∑ i ∈ s, F i V) B :=
  .of_dependsOn_comp_ofBond <|
    dependsOn_finsetSum (f := fun i ↦ F i ∘ ofBond) s fun i hi ↦ (hF i hi).dependsOn_comp_ofBond

/-- **A family of functions which read `B` only, as one function with values in the functions on
the parameters, reads `B` only.** -/
theorem dependsOnBonds_pi {F : γ → Data G S → α} (hF : ∀ a, DependsOnBonds (F a) B) :
    DependsOnBonds (fun V a ↦ F a V) B :=
  .of_dependsOn_comp_ofBond <|
    dependsOn_pi (f := fun a ↦ F a ∘ ofBond) fun a ↦ (hF a).dependsOn_comp_ofBond

/-- **The integral over a parameter of functions which read `B` only reads `B` only.** -/
theorem dependsOnBonds_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace γ] (μ : Measure γ) {F : γ → Data G S → E}
    (hF : ∀ a, DependsOnBonds (F a) B) : DependsOnBonds (fun V ↦ ∫ a, F a V ∂μ) B :=
  (dependsOnBonds_pi hF).comp fun f ↦ ∫ a, f a ∂μ

/-- **A function defined by cases on a condition, all of which read `B` only, reads `B` only.** -/
theorem DependsOnBonds.ite {p : Data G S → Prop} [DecidablePred p] (hp : DependsOnBonds p B)
    (hF : DependsOnBonds F B) (hF' : DependsOnBonds F' B) :
    DependsOnBonds (fun V ↦ if p V then F V else F' V) B :=
  .of_dependsOn_comp_ofBond (hp.dependsOn_comp_ofBond.ite (p := p ∘ ofBond)
    hF.dependsOn_comp_ofBond hF'.dependsOn_comp_ofBond)

/-- **Precomposition with a map of data which reads `B'` on `B`.** -/
theorem DependsOnBonds.comp_data (hF : DependsOnBonds F B) {T : Data G S → Data G S}
    (hT : ∀ ⦃V V'⦄, Set.EqOn V.toBond V'.toBond B' → Set.EqOn (T V).toBond (T V').toBond B) :
    DependsOnBonds (fun V ↦ F (T V)) B' :=
  fun _ _ hV ↦ hF (hT hV)

/-! ### Data pieced together -/

variable {Bs : ∀ i, i ≤ S.k → Finset (Fin 4 × Site (S.cellNum i))}

/-- **Pieced data, as a function on the bonds, are the two functions pieced along the pieced
bonds.** -/
theorem toBond_piecewise [∀ b, Decidable (b ∈ S.bondSet Bs)] (W W' : Data G S) :
    (piecewise Bs W W').toBond = (S.bondSet Bs).piecewise W.toBond W'.toBond := by
  ext b : 1
  by_cases hb : b ∈ S.bondSet Bs
  · rw [Set.piecewise_eq_of_mem _ _ _ hb]
    exact piecewise_apply_of_mem hb.1 hb.2
  · rw [Set.piecewise_eq_of_notMem _ _ _ hb]
    by_cases hi : b.1 ≤ S.k
    · exact piecewise_apply_of_notMem hi fun h ↦ hb ⟨hi, h⟩
    · simp only [toBond_apply, piecewise_apply_of_not_le W W' hi]

/-- **Pieced data are the first data on the pieced bonds.** -/
theorem piecewise_eqOn_bondSet (W W' : Data G S) :
    Set.EqOn (piecewise Bs W W').toBond W.toBond (S.bondSet Bs) := by
  classical
  exact toBond_piecewise W W' ▸ Set.piecewise_eqOn _ _ _

/-- **Pieced data are the second data off the pieced bonds.** -/
theorem piecewise_eqOn_compl_bondSet (W W' : Data G S) :
    Set.EqOn (piecewise Bs W W').toBond W'.toBond (S.bondSet Bs)ᶜ := by
  classical
  exact toBond_piecewise W W' ▸ Set.piecewise_eqOn_compl _ _ _

/-- **Pieced data agree on a set of bonds where their pieces do**: the first pieces on its pieced
bonds, the second ones on the others (`Set.EqOn.piecewise`). -/
theorem eqOn_piecewise {B : Set S.Bond} {W₁ W₁' W₂ W₂' : Data G S}
    (h₁ : Set.EqOn W₁.toBond W₁'.toBond (B ∩ S.bondSet Bs))
    (h₂ : Set.EqOn W₂.toBond W₂'.toBond (B \ S.bondSet Bs)) :
    Set.EqOn (piecewise Bs W₁ W₂).toBond (piecewise Bs W₁' W₂').toBond B := by
  classical
  rw [toBond_piecewise, toBond_piecewise]
  exact h₁.piecewise h₂

/-- **`W ↦ piecewise B W W'` reads the pieced bonds only.** -/
theorem dependsOnBonds_piecewise (W' : Data G S) :
    DependsOnBonds (fun W ↦ piecewise Bs W W') (S.bondSet Bs) := fun _ _ h ↦
  toBond_injective <| funext fun _ ↦
    eqOn_piecewise (B := Set.univ) (fun _ hb ↦ h hb.2) (fun _ _ ↦ rfl) (Set.mem_univ _)

/-- **At data pieced on bonds which `F` does not read, `F` takes the value at the second data.** -/
theorem DependsOnBonds.apply_piecewise (hF : DependsOnBonds F B) (h : Disjoint B (S.bondSet Bs))
    (W W' : Data G S) : F (piecewise Bs W W') = F W' :=
  hF fun _ hb ↦ piecewise_eqOn_compl_bondSet W W' (Set.disjoint_left.1 h hb)

/-! ### Gauge transformations -/

/-- **A gauge transformation fixes the data at a bond at both of whose end-centres it is `1`.** -/
theorem gauge_apply_eq_self {w : Site S.size → G.carrier} (V : Data G S) {i : ℕ} (hi : i ≤ S.k)
    {μ : Fin 4} {y : Site (S.cellNum i)} (h₁ : w ((S.cells i hi).centre y) = 1)
    (h₂ : w ((S.cells i hi).centre (y + unit _ μ)) = 1) : V.gauge w i μ y = V i μ y := by
  rw [gauge_apply_of_le _ _ hi]
  change w _ * V i μ y * (w _)⁻¹ = _
  rw [h₁, one_mul]
  exact (congrArg (fun g ↦ V i μ y * g⁻¹) h₂).trans (by rw [inv_one, mul_one])

/-- **A gauge transformation which is `1` off `Y` fixes the data on the bonds with no end in
`Y`.** -/
theorem gauge_apply_of_notMem_bondsMeeting {Y : Finset (Site S.size)}
    {w : Site S.size → G.carrier} (hw : ∀ x ∉ Y, w x = 1) (V : Data G S) {i : ℕ} {hi : i ≤ S.k}
    {b : Fin 4 × Site (S.cellNum i)} (hb : b ∉ S.bondsMeeting i hi Y) :
    V.gauge w i b.1 b.2 = V i b.1 b.2 :=
  let ⟨h₁, h₂⟩ := not_or.1 (mt Scales.mem_bondsMeeting.2 hb)
  V.gauge_apply_eq_self hi (hw _ h₁) (hw _ h₂)

/-- **The transforms of two data at a bond of `T^{(i)}` agree** if the data agree there and the
transformations at its ends. -/
theorem gauge_apply_congr {V V' : Data G S} {u v : Site S.size → G.carrier} {i : ℕ} (hi : i ≤ S.k)
    {b : Fin 4 × Site (S.cellNum i)} (hV : V i b.1 b.2 = V' i b.1 b.2)
    (h₁ : u ((S.cells i hi).centre b.2) = v ((S.cells i hi).centre b.2))
    (h₂ : u ((S.cells i hi).centre (b.2 + unit _ b.1)) =
      v ((S.cells i hi).centre (b.2 + unit _ b.1))) :
    V.gauge u i b.1 b.2 = V'.gauge v i b.1 b.2 := by
  rw [gauge_apply_of_le _ _ hi, gauge_apply_of_le _ _ hi]
  change u _ * V i b.1 b.2 * (u _)⁻¹ = v _ * V' i b.1 b.2 * (v _)⁻¹
  rw [hV, h₁]
  exact congrArg (fun g ↦ v _ * V' i b.1 b.2 * g⁻¹) h₂

/-- **A gauge transformation fixes the data on the bonds at both of whose end-centres it is
`1`.** -/
theorem eqOn_gauge_of_forall {w : Site S.size → G.carrier} (V : Data G S)
    (hw : ∀ b ∈ B, ∀ hi : b.1 ≤ S.k, w ((S.cells b.1 hi).centre b.2.2) = 1 ∧
      w ((S.cells b.1 hi).centre (b.2.2 + unit _ b.2.1)) = 1) :
    Set.EqOn (V.gauge w).toBond V.toBond B := by
  intro b hb
  by_cases hi : b.1 ≤ S.k
  · exact gauge_apply_eq_self V hi (hw b hb hi).1 (hw b hb hi).2
  · exact toBond_gauge_of_not_le V w hi

/-- **A gauge transformation which is `1` on `W` fixes the data on the bonds in `W`.** -/
theorem eqOn_gauge_bondsUpTo {n : ℕ} {W : Finset (Site S.size)} {w : Site S.size → G.carrier}
    (V : Data G S) (hw : ∀ x ∈ W, w x = 1) :
    Set.EqOn (V.gauge w).toBond V.toBond (S.bondsUpTo n W) :=
  eqOn_gauge_of_forall V fun _ hb _ ↦
    let ⟨_, _, h₁, h₂⟩ := Scales.mem_bondsUpTo.1 hb
    ⟨hw _ h₁, hw _ h₂⟩

/-- **Agreement on a set of bonds survives a common gauge transformation**: the transform by `w` of
the data at a bond is a bijective function of their value there. -/
theorem eqOn_gauge_iff {w : Site S.size → G.carrier} {V V' : Data G S} :
    Set.EqOn (V.gauge w).toBond (V'.gauge w).toBond B ↔ Set.EqOn V.toBond V'.toBond B := by
  refine forall₂_congr fun b _ ↦ ?_
  by_cases hi : b.1 ≤ S.k
  · rw [toBond_gauge_of_le _ _ hi, toBond_gauge_of_le _ _ hi]
    exact GField.gauge_apply_eq_iff _ _ _ _ _
  · rw [toBond_gauge_of_not_le _ _ hi, toBond_gauge_of_not_le _ _ hi]

/-- **A function which reads `B` only, after a gauge transformation, reads `B` only.** -/
theorem DependsOnBonds.comp_gauge (hF : DependsOnBonds F B) (w : Site S.size → G.carrier) :
    DependsOnBonds (fun V ↦ F (V.gauge w)) B :=
  hF.comp_data fun _ _ hV ↦ eqOn_gauge_iff.2 hV

end Data

end WilsonLoop

end CoreLean
