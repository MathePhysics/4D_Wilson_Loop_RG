module

public import CoreLean.WilsonLoop.Core.BareFibreIntegrand
public import CoreLean.WilsonLoop.Core.BondStencilVertices
public import CoreLean.WilsonLoop.Core.LevelOperatorsCast
public import CoreLean.WilsonLoop.Core.UnitCentralMapAnalytic
public import CoreLean.WilsonLoop.Core.UnitMapsAnalytic
public import CoreLean.WilsonLoop.Core.UnitTransportTransfer
public import CoreLean.WilsonLoop.Sanity.Gauge

/-!
# Local maps of the unit lattice are decimated bond-local stencils

The maps of the unit lattice of a step, the average `Q̃` with the inverses `(L q_c)⁻¹` and the
linear parts `B̃(y, x)` of the transports, are given at a configuration `V` by one function of
the values of `V` and of the form on the box `[-L/2, 3L/2]⁴` from the image `L y` of a site of the
block lattice, the same on all the tori, which is analytic in `V` near `V = 1` (Core
`prop:relative-average`(viii), "One function for all scales"; `lem:unit-average-bond`(i),
`lem:group-mean`).  This file treats all such maps at once (`LocalBlockMap`).  On the `𝔤`-valued
forms, at the configuration `e^{iz}` of a field `z` on the bonds, such a map is a decimated
bond-local stencil, whose shifts and slots are the points of the box and whose coefficients are real
analytic at `0` and the same on all the tori (Supplement `S-sec:symbols`, "Symbols").

## Main definitions

* `LocalBlockMap N L`: a map which is one analytic function on the boxes for all the tori.
* `LocalBlockMap.bondMap`: the map of the `𝔤`-valued `ℓ²` forms.
* `LocalBlockMap.coeff`: the coefficients of its stencil.
* `LocalBlockMap.starAverage`, `LocalBlockMap.transport`: the maps `(L q_c)⁻¹ (L Q̃ B)(c)` and
  `B̃(y, x)`.

## Main statements

* `LocalBlockMap.analyticAt_coeff`: the coefficients are real analytic at `0`.
* `LocalBlockMap.isDecimatedBondLocalStencil_bondMap`: **the map is a decimated bond-local
  stencil**.

## References

* Core (`BALABAN_CORE.tex`) `prop:relative-average`(viii), `def:unit-average`,
  `lem:unit-average-bond`, `def:unit-form`(i), `lem:group-mean`.
* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Symbols"), `S-prop:current-terms`(d).
-/

@[expose] public section

open Filter
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup LatticePaths RelativeAverage AxialReference

local notation "Mat[" N "]" => Matrix (Fin N) (Fin N) ℂ

/-- **A local map of the unit lattice** (Core `prop:relative-average`(viii), "One function for all
scales"): on every torus `(ℤ/Lm)^4`, for every configuration `V` and every bond `c` of the block
lattice `(ℤ/m)^4`, a linear map of the `1`-forms to the matrices, which is one function of the
values of `V` and of the form on the box `[-L/2, 3L/2]⁴` from the image `L c₋` of the first end of
`c`, on all the tori of at least two blocks per side, and is analytic in `V` near `V = 1`. -/
structure LocalBlockMap (N L : ℕ) where
  /-- The map at a configuration and a bond of the block lattice. -/
  toFun : ∀ {m : ℕ} [NeZero (L * m)], Config N (L * m) → Fin 4 × Site m →
    Form1 N (L * m) →ₗ[ℂ] Mat[N]
  /-- The map is one function of the data on the box. -/
  apply_eq_of_forall_inR : ∀ {m m' : ℕ} [NeZero (L * m)] [NeZero (L * m')], 2 ≤ m → 2 ≤ m' →
    ∀ {V : Config N (L * m)} {V' : Config N (L * m')} (μ : Fin 4) {y : Site m} {y' : Site m'},
      (∀ v, InR (L / 2) v → ∀ ν,
        V ν (ofs (scaleSite L y) v) = V' ν (ofs (scaleSite L y') v)) → ∀ B : Form1 N (L * m),
          toFun V (μ, y) B =
            toFun V' (μ, y') (boxTransport (L / 2) (scaleSite L y) (scaleSite L y') B)
  /-- The map is analytic along the analytic families through `1`. -/
  analyticAt_apply : ∀ {m : ℕ} [NeZero (L * m)], 2 ≤ m →
    ∀ {V : Form1 N (L * m) → Config N (L * m)} {p₀ : Form1 N (L * m)},
      (∀ σ w, AnalyticAt ℂ (fun p ↦ ((V p σ w : Mat[N]ˣ) : Mat[N])) p₀) → V p₀ = 1 →
        ∀ (c : Fin 4 × Site m) (B : Form1 N (L * m)),
          AnalyticAt ℂ (fun p ↦ toFun (V p) c B) p₀

namespace LocalBlockMap

variable {N L : ℕ}

instance : CoeFun (LocalBlockMap N L) fun _ ↦ ∀ {m : ℕ} [NeZero (L * m)], Config N (L * m) →
    Fin 4 × Site m → Form1 N (L * m) →ₗ[ℂ] Mat[N] :=
  ⟨toFun⟩

variable {G : GaugeGroup N} (hG : G.LieInput) (Φ : LocalBlockMap N L)

/-! ### The map of the forms with values in the Lie algebra -/

/-- **The local map on the `𝔤`-valued `ℓ²` forms**, projected to `𝔤`: from the forms of the unit
lattice to the forms of the block lattice. -/
def bondMap {m : ℕ} [NeZero (L * m)] (V : Config N (L * m)) :
    LieSpace.L2 hG (Fin 4 × Site (L * m)) →ₗ[ℝ] LieSpace.L2 hG (Fin 4 × Site m) :=
  (WithLp.linearEquiv 2 ℝ (Fin 4 × Site m → LieSpace hG)).symm.toLinearMap ∘ₗ
    LinearMap.pi fun c ↦ LieSpace.proj hG ∘ₗ (Φ.toFun V c).restrictScalars ℝ ∘ₗ
      LieSpace.valForm1L2 hG (L * m)

@[simp]
theorem bondMap_apply {m : ℕ} [NeZero (L * m)] (V : Config N (L * m))
    (f : LieSpace.L2 hG (Fin 4 × Site (L * m))) (c : Fin 4 × Site m) :
    (Φ.bondMap hG V f).ofLp c = LieSpace.proj hG (Φ.toFun V c (LieSpace.valForm1L2 hG _ f)) :=
  rfl

section Stencil

/-! ### The coefficients -/

variable [NeZero L]

/-- **The coefficients of a local map**: from the component `ν` at the point `x` of the box to the
component `μ`, at the field `β` on the bonds of the reference torus `(ℤ/2L)^4`, which holds the box
of a bond: the map at the bond `(μ, 0)` and the configuration `e^{iβ}`, applied to the form with the
value `X` at the bond `(ν, x)` only, projected to `𝔤`. -/
def coeff (x : Site (L * 2)) (μ ν : Fin 4 × Unit) (β : Fin 4 × Site (L * 2) → LieSpace hG) :
    LieSpace hG →L[ℝ] LieSpace hG :=
  LinearMap.toContinuousLinearMap (LieSpace.proj hG ∘ₗ
    (Φ.toFun (expField hG 1 β).toConfig (μ.1, 0)).restrictScalars ℝ ∘ₗ
      (LinearMap.single ℝ _ ν.1 ∘ₗ LinearMap.single ℝ _ x) ∘ₗ LieSpace.val (hG := hG))

theorem coeff_apply (x : Site (L * 2)) (μ ν : Fin 4 × Unit)
    (β : Fin 4 × Site (L * 2) → LieSpace hG) (X : LieSpace hG) :
    Φ.coeff hG x μ ν β X = LieSpace.proj hG (Φ.toFun (expField hG 1 β).toConfig (μ.1, 0)
      (Pi.single ν.1 (Pi.single x (LieSpace.val X)))) :=
  rfl

/-- **The coefficients are real analytic at `0`**: `β ↦ e^{iβ}` is a real analytic family through
`1` (`analyticAt_expField_apply`), and the map is holomorphic along the complex families. -/
theorem analyticAt_coeff [NeZero N] (x : Site (L * 2)) (μ ν : Fin 4 × Unit) :
    AnalyticAt ℝ (Φ.coeff hG x μ ν) 0 :=
  analyticAt_toContinuousLinearMap_iff.2 fun X ↦
    ((LieSpace.proj hG).toContinuousLinearMap.analyticAt _).comp
      (Config.analyticAt_comp_of_forall_analyticAt
        (F := fun W ↦ Φ.toFun W (μ.1, 0) (Pi.single ν.1 (Pi.single x (LieSpace.val X))))
        (fun _ _ hW hW₀ ↦ Φ.analyticAt_apply le_rfl hW
          (hW₀.trans (by rw [expField_zero]; rfl)) _ _)
        fun σ w ↦ analyticAt_expField_apply hG 1 σ w 0)

/-! ### The stencil -/

/-- The points of the torus of two blocks per side are the points of the box. -/
theorem inR_rep (hL : Odd L) (z : Site (L * 2)) : InR (L / 2) (rep 0 (L / 2) z) := fun σ ↦ by
  have h := rep_range 0 (L / 2) z σ
  have := Nat.odd_iff.1 hL
  constructor <;> push_cast at h ⊢ <;> omega

/-- The offsets of the points of the box are at most `2L`. -/
theorem abs_rep_le (hL : Odd L) (z : Site (L * 2)) (σ : Fin 4) :
    |rep 0 (L / 2) z σ| ≤ (2 * L : ℕ) := by
  have h := inR_rep hL z σ
  have := hL.pos
  rw [abs_le]
  push_cast at h ⊢
  omega

attribute [local instance] AddAction.prodSnd

/-- **A local map is a decimated bond-local stencil** (Supplement `S-sec:symbols`, "Symbols"; Core
`prop:relative-average`(viii)): at the configuration `e^{iz}` of a field `z` on the bonds of the
unit lattice, the value at the bond `(μ, y)` reads the form and the field on the box from `L y`,
with the coefficients `coeff`.  The unit lattice and the block lattice are read along equalities of
the sizes, as on the chain. -/
theorem isDecimatedBondLocalStencil_bondMap [NeZero N] (hL : Odd L) {m M M' : ℕ}
    [NeZero (L * m)] [NeZero M] [NeZero m] [NeZero M'] (hm : 2 ≤ m) (e : M = L * m) (e' : M' = m)
    {ι : Site M' → Site M} (hι : ∀ y, (ι y).cast e = scaleSite L (y.cast e')) :
    IsDecimatedBondLocalStencil
      ((AddAction.FundamentalChart.self (Site M)).prodSnd (Fin 4))
      ((AddAction.FundamentalChart.self (Site M')).prodSnd (Fin 4)) ι ι
      (fun x : Site (L * 2) ↦ rep 0 (L / 2) x) Prod.fst
      (fun b : Fin 4 × Site (L * 2) ↦ rep 0 (L / 2) b.2) (Φ.coeff hG)
      (bareMapFamily hG fun V : Config N M ↦
        (LieSpace.castForm1L2 hG e'.symm).toLinearMap ∘ₗ Φ.bondMap hG (V.cast e) ∘ₗ
          (LieSpace.castForm1L2 hG e).toLinearMap) := by
  subst e' e
  rintro b f y ⟨μ, ⟨⟩⟩
  obtain rfl : ι = scaleSite L := funext hι
  have hn := (Nat.four_mul_div_two_add_two_le_mul_iff hL).2 (le_refl 2)
  simp only [AddAction.FundamentalChart.prodSnd_equiv_apply,
    AddAction.FundamentalChart.self_equiv_apply, Fintype.sum_prod_type, Fintype.sum_unique,
    coeff_apply]
  change LieSpace.proj hG (Φ.toFun (expField hG 1 b).toConfig (μ, y)
    (LieSpace.valForm1L2 hG _ f)) = _
  have h0 : scaleSite L (0 : Site 2) = 0 := scaleSite_zero L
  rw [Φ.apply_eq_of_forall_inR hm le_rfl (V' := (expField hG 1 fun c : Fin 4 × Site (L * 2) ↦
    b (c.1, scaleSite L y + fun i ↦ (rep 0 (L / 2) c.2 i : ZMod (L * M')))).toConfig) μ (y' := 0)
      fun v hv ν ↦ ?_]
  · have hB : boxTransport (L / 2) (scaleSite L y) (scaleSite L (0 : Site 2))
        (LieSpace.valForm1L2 hG _ f) = ∑ x, ∑ ν, Pi.single ν (Pi.single x (LieSpace.val (f.ofLp
          (ν, scaleSite L y + fun i ↦ (rep 0 (L / 2) x i : ZMod (L * M')))))) := by
      funext ν x
      simp only [Finset.sum_apply, Pi.single_apply, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      rw [h0, boxTransport_apply, ite_eq_left_of_eq_true _ _ (eq_true (inR_rep hL x))]
      rfl
    rw [hB]
    simp only [map_sum]
  · rw [h0]
    simp only [expField_apply, GField.toConfig_apply, rep_ofs_of_inR hn hv]
    rfl

end Stencil

/-! ### The maps of the average and of the transports -/

/-- **The average with the inverses of the central bonds** (Core `def:unit-average`(i), (ii)), at
the radius `0 < r ≤ 1` of the logarithms: `B ↦ (L q_c(V))⁻¹ (L Q̃(V) B)(c)`, the value of `h L Q̃ B`
at the central bond of `c`.  It is a local map of the unit lattice
(`unitQc_eq_of_forall_inR`, `unitQ_apply_eq_of_forall_inR`), analytic near `V = 1`, where the maps
`L q_c` are invertible (`isUnit_smul_unitQc_one`). -/
def starAverage (N : ℕ) [NeZero N] {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) (hL : Odd L) :
    LocalBlockMap N L where
  toFun V c := (Ring.inverse ((L : ℂ) • unitQc r L V c) ∘L Form1.eval c ∘L
    ((L : ℂ) • unitQ r L V)).toLinearMap
  apply_eq_of_forall_inR hm hm' V V' μ y y' hV B := by
    change Ring.inverse ((L : ℂ) • unitQc r L V (μ, y)) ((L : ℂ) • unitQ r L V B μ y) =
      Ring.inverse ((L : ℂ) • unitQc r L V' (μ, y')) ((L : ℂ) • unitQ r L V' _ μ y')
    rw [unitQc_eq_of_forall_inR hL hm hm' (c := (μ, y)) (c' := (μ, y')) rfl hV,
      unitQ_apply_eq_of_forall_inR hL hm hm' μ hV B]
  analyticAt_apply {m _} hm V p₀ hV h1 c B := by
    have : NeZero m := ⟨by omega⟩
    have hg : (V p₀).AvgLoopsLtAt r L c.1 c.2 := by rw [h1]; exact Config.avgLoopsLtAt_one hr
    obtain ⟨u, hu⟩ := isUnit_smul_unitQc_one (N := N) hL hm hr c
    have hi := analyticAt_inverse (𝕜 := ℂ) u
    rw [hu, ← h1] at hi
    exact (hi.comp_of_eq (analyticAt_smul_unitQc_comp hL hr₁ hV hg) rfl).clm_apply
      ((analyticAt_unitQ_apply_comp hL hr₁ hV hg analyticAt_const).fun_const_smul (c := (L : ℂ)))

/-- **The linear part of the transport to a point of a block** (Core `def:unit-form`(i)):
`B ↦ B̃(y, x)` at the bonds `(0, y)` in the first direction, and `0` at the others.  It is a local
map of the unit lattice (`unitTransportLin_apply_eq_of_forall_inR`), analytic near `V = 1`, where
the transports are holomorphic means (`RelativeAverage.goodAt_oneC`). -/
def transport (N : ℕ) [NeZero N] (hL : Odd L) (x : blockPts L) : LocalBlockMap N L where
  toFun V c := if c.1 = 0 then (unitTransportLin L V c.2 x).toLinearMap else 0
  apply_eq_of_forall_inR hm hm' V V' μ y y' hV B := by
    dsimp only
    split_ifs
    · exact unitTransportLin_apply_eq_of_forall_inR hL hm hm' hV x B
    · rfl
  analyticAt_apply hm V p₀ hV h1 c B := by
    split_ifs
    · exact (analyticAt_unitTransportLin_comp hV (by rw [h1]; exact goodAt_oneC _ _) x).clm_apply
        analyticAt_const
    · exact analyticAt_const

theorem starAverage_apply [NeZero N] {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) (hL : Odd L) {m : ℕ}
    [NeZero (L * m)] (V : Config N (L * m)) (c : Fin 4 × Site m) (B : Form1 N (L * m)) :
    (starAverage N hr hr₁ hL).toFun V c B =
      Ring.inverse ((L : ℂ) • unitQc r L V c) (((L : ℂ) • unitQ r L V B) c.1 c.2) :=
  rfl

theorem transport_apply [NeZero N] (hL : Odd L) (x : blockPts L) {m : ℕ} [NeZero (L * m)]
    (V : Config N (L * m)) (c : Fin 4 × Site m) (B : Form1 N (L * m)) :
    (transport N hL x).toFun V c B = if c.1 = 0 then unitTransportLin L V c.2 x B else 0 := by
  simp only [transport]
  split_ifs <;> rfl

end LocalBlockMap

end CoreLean.WilsonLoop
