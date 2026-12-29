module

public import CoreLean.AverageHolo
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Ring.ListProdExp
public import CoreLean.WilsonLoop.GaugeGroup.ComplexRepresentation
public import CoreLean.WilsonLoop.Lattice.GFieldConfig

/-!
# Transports of a representation at the moved configurations `e^{iB¹}⋯e^{iBᵐ}V`

The tensors of the large-field step of [WL] (`lem:tensor-size`, `lem:tensor-members`) are built
from the transports `π(𝐔(γ))` of the loops at the complexified configurations
`𝐔 = e^{iηH(s,t)}e^{iηa'}U`: a gauge field `U` with values in `G`, moved successively by two
`1`-forms with values in `𝔤^c`.  They are holomorphic in the parameters, and bounded bond by bond,
`‖π(𝐔(b))‖ ≤ e^{c'_π η(|H(b)| + |a'(b)|)}`, hence by `e^{c'_π‖a'‖_∞|γ|}` for `H = 0`.

This file defines these transports for a continuous unitary representation `π : G → U(d)`
(`CoreLean.WilsonLoop.UnitaryRep`), a gauge field `V` with values in `G` and an ordered list
`Bs = [B¹, …, Bᵐ]` of `1`-forms with matrix values, the configuration `e^{iB¹}⋯e^{iBᵐ}V`.  On a
positive bond `b` the transport is `π_c(e^{iB¹(b)})⋯π_c(e^{iBᵐ(b)}) π(V(b))`, with the
complexified exponential `π_c(e^{iX}) = e^{iπ_*(X)}` (`UnitaryRep.complexExp`), and on the
reversed bond it is the inverse `π(V(b))⁻¹ π_c(e^{-iBᵐ(b)})⋯π_c(e^{-iB¹(b)})`; along a path it is
the ordered product over the bonds.

## Main definitions

* `CoreLean.WilsonLoop.UnitaryRep.linkTransportC`, `UnitaryRep.linkTransportCInv`: the transport
  along a positive bond and along its reverse.
* `CoreLean.WilsonLoop.UnitaryRep.bondTransportC`, `UnitaryRep.transportC`: the transports along a
  bond and along a path.
* `CoreLean.WilsonLoop.GField.move V B hB`: the gauge field `e^{iB}V` for `B` with values in `𝔤`.

## Main statements

* `CoreLean.WilsonLoop.UnitaryRep.bondTransportC_rev_mul`, `UnitaryRep.transportC_reverse_mul`:
  the transport along the reversed bond or path is the inverse.
* `CoreLean.WilsonLoop.UnitaryRep.bondTransportC_congr`: the transport along a bond reads the moves
  at the positive bond which carries it only; `UnitaryRep.bondTransportC_zero_cons`: a zero move
  does not change it.
* `CoreLean.WilsonLoop.UnitaryRep.transportC_nil_left`: without moves, `π(V(γ))`.
* `CoreLean.WilsonLoop.UnitaryRep.transportC_append_singleton`: a last move by a `1`-form with
  values in `𝔤` is a move of the gauge field, `e^{iBᵐ}V`; hence `UnitaryRep.transportC_singleton`:
  for one move with values in `𝔤`, the transport is `π((e^{iB}V)(γ))`, the transport of upstream's
  moved configuration `CoreLean.AverageHolo.moveC V B` (`GField.toConfig_move`).
* `CoreLean.WilsonLoop.UnitaryRep.analyticAt_transportC`: the transport is entire in the moves;
  `UnitaryRep.analyticAt_transportC_comp`, `UnitaryRep.analyticAt_bondTransportC_comp`,
  `UnitaryRep.differentiableAt_transportC_comp`, `UnitaryRep.differentiableOn_transportC_comp`: it
  is analytic, resp. holomorphic, along a list of analytic, resp. holomorphic, families of moves.
* `CoreLean.WilsonLoop.UnitaryRep.continuous_transportC`: it is continuous in the gauge field and
  the moves jointly; `UnitaryRep.continuous_transportC_comp`: along continuous families of them.
* `CoreLean.WilsonLoop.UnitaryRep.norm_bondTransportC_le_of_norm_complexExp_le`,
  `UnitaryRep.norm_transportC_le_of_norm_complexExp_le`: from any even bound `e^{f(X)}` on
  `π_c(e^{iX})`, the bound `e^{Σ_j f(Bʲ(b))}` bond by bond and its product along a path;
  `UnitaryRep.norm_bondTransportC_le_add`, `UnitaryRep.norm_transportC_le_add`: with
  `f(X) = c_π(‖ℜX‖ + ‖ℑX‖)`.
* `CoreLean.WilsonLoop.UnitaryRep.norm_bondTransportC_le`, `UnitaryRep.norm_transportC_le`: for
  moves with values in `𝔤^c` on the bonds of `γ`, `‖π_c(𝐔(b))‖ ≤ e^{2c_π Σ_j ‖Bʲ(b)‖}` bond by
  bond, and `‖π_c(𝐔(γ))‖ ≤ e^{2c_π Σ_{b ∈ γ} Σ_j ‖Bʲ(b)‖}`;
  `UnitaryRep.norm_transportC_le_of_forall_le`: with `Σ_j ‖Bʲ(b)‖ ≤ a` on the bonds of `γ`,
  `e^{2c_π a |γ|}`, `|γ|` the number of bonds; `UnitaryRep.norm_transportC_le_sum_norm`: with the
  suprema `‖Bʲ‖`, `e^{2c_π (Σ_j ‖Bʲ‖)|γ|}`.
* `CoreLean.AverageHolo.norm_Yb`: the exponents of upstream's `moveC U B` have the norms of `B` at
  the positive bonds carrying them.

## Implementation notes

* The transports are defined for every continuous unitary representation, irreducible or not:
  nothing here uses irreducibility.  The transports of an irreducible representation `π`
  (`CoreLean.WilsonLoop.Irrep`, as the loops of an ensemble carry) are those of
  `π.toUnitaryRep`, and every statement below specialises to it as it stands; there is no second
  copy of the transports for `Irrep`.
* The transport is a function of the representative `(V, B¹, …, Bᵐ)` of the configuration, not of
  its matrices `e^{iB¹(b)}⋯e^{iBᵐ(b)}V(b)` alone: see the implementation notes of
  `GaugeGroup/ComplexRepresentation.lean`.  For real moves it is the transport of `π` at the moved
  gauge field (`UnitaryRep.transportC_append_singleton`).
* [WL]'s configuration `e^{iηH(s,t)}e^{iηa'}U` is `Bs = [ηH(s,t), ηa']` over `V = U`, the factor
  `η` absorbed into the moves; its bound `e^{c'_π η(|H(b)| + |a'(b)|)}` per bond is
  `UnitaryRep.norm_bondTransportC_le` with `2c_π‖X‖ ≤ c'_π|X|`.  Writing the product of the two
  moves as a single move `e^{iB}` would need the logarithm of the Core (`lem:product`), the
  multiplicativity of `π_c` on `G^c`, and a worse bound `‖log(e^{iX}e^{iY})‖` in place of
  `‖X‖ + ‖Y‖`.

## References

* [WL] `lem:tensor-size` and its proof (the paragraph before `eq:tensor-size-condition`),
  `lem:tensor-members`.
-/

@[expose] public section

open Complex

open scoped Matrix.Norms.L2Operator ComplexStarModule

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N n : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-! ### The moved gauge field `e^{iB}V` -/

/-- **The exponents of upstream's moved configuration have the norms of the move**: the exponent
`Y_t` of `CoreLean.AverageHolo.moveC U B` on the bond `t` (`AverageHolo.val_moveC`) is `B` or
`-Ad_{U(t⁺)⁻¹} B` at the positive bond `t⁺` carrying `t`, of the same operator norm for `U` with
values in `G`. -/
theorem _root_.CoreLean.AverageHolo.norm_Yb [NeZero n] {U : Config N n}
    (hU : LatticeKappa.IsGField G U) (B : Fin 4 → Site n → Mat) (t : Bond n) :
    ‖AverageHolo.Yb U B t‖ = ‖B t.posCoord.1 t.posCoord.2‖ := by
  obtain ⟨x, μ, s⟩ := t
  cases s
  · simp only [AverageHolo.Yb, Bool.false_eq_true, ↓reduceIte, norm_neg, Bond.posCoord_mk_false]
    exact GaugeGroup.opNorm_Ad (G.carrier.inv_mem (hU _ _)) _
  · simp [AverageHolo.Yb]

/-- **The moved gauge field `e^{iB} V`** for `B` with values in `𝔤`: a gauge field with values in
`G`, whose configuration is upstream's `CoreLean.AverageHolo.moveC` (`GField.toConfig_move`). -/
def GField.move (V : GField G n) (B : Fin 4 → Site n → Mat) (hB : ∀ μ x, B μ x ∈ G.lie) :
    GField G n :=
  fun μ x ↦ ⟨expU (I • B μ x) * V μ x,
    G.carrier.mul_mem (GaugeGroup.expU_I_smul_mem (hB μ x)) (V μ x).2⟩

theorem GField.coe_move_apply (V : GField G n) (B : Fin 4 → Site n → Mat)
    (hB : ∀ μ x, B μ x ∈ G.lie) (μ : Fin 4) (x : Site n) :
    ((V.move B hB μ x : G.carrier) : (Matrix (Fin N) (Fin N) ℂ)ˣ) = expU (I • B μ x) * V μ x :=
  rfl

/-- The moved gauge field depends on the move only, not on the proof that its values lie in `𝔤`:
two equal moves give the same field. -/
theorem GField.move_congr (V : GField G n) {B₁ B₂ : Fin 4 → Site n → Mat} (h : B₁ = B₂)
    (hB₁ : ∀ μ x, B₁ μ x ∈ G.lie) (hB₂ : ∀ μ x, B₂ μ x ∈ G.lie) :
    V.move B₁ hB₁ = V.move B₂ hB₂ := by
  subst h
  rfl

/-- **The move by `0` is the identity**: `e^{i0} V = V`. -/
@[simp]
theorem GField.move_zero (V : GField G n) (h : ∀ μ x, (0 : Fin 4 → Site n → Mat) μ x ∈ G.lie) :
    V.move 0 h = V := by
  funext μ x
  refine Subtype.ext ?_
  rw [GField.coe_move_apply]
  simp

theorem GField.toConfig_move [NeZero n] (V : GField G n) (B : Fin 4 → Site n → Mat)
    (hB : ∀ μ x, B μ x ∈ G.lie) : (V.move B hB).toConfig = AverageHolo.moveC V.toConfig B :=
  rfl

/-- The moved gauge field is the exponential chart of the gauge fields centred at `V`
(`GaugeGroup.LieSpace.expChartAt`), read on the positive bonds `(μ, x)`. -/
theorem GField.move_apply_eq_expChartAt (hG : G.LieInput) (V : GField G n)
    (B : Fin 4 → Site n → Mat) (hB : ∀ μ x, B μ x ∈ G.lie) (μ : Fin 4) (x : Site n) :
    V.move B hB μ x = GaugeGroup.LieSpace.expChartAt (fun p : Fin 4 × Site n ↦ V p.1 p.2)
      (fun p ↦ GaugeGroup.LieSpace.mk (hG := hG) (B p.1 p.2) (hB p.1 p.2)) (μ, x) :=
  rfl

namespace UnitaryRep

variable {d : ℕ} (π : UnitaryRep G d) (hG : G.LieInput)

/-! ### The transports -/

/-- **The transport of `π` along the positive bond `(μ, x)` at `e^{iB¹}⋯e^{iBᵐ}V`**:
`π_c(e^{iB¹(μ,x)})⋯π_c(e^{iBᵐ(μ,x)}) π(V(μ,x))`. -/
def linkTransportC (V : GField G n) (Bs : List (Fin 4 → Site n → Mat)) (μ : Fin 4) (x : Site n) :
    Matrix (Fin d) (Fin d) ℂ :=
  (Bs.map fun B ↦ π.complexExp hG (B μ x)).prod * (π (V μ x) : Matrix (Fin d) (Fin d) ℂ)

/-- **The transport of `π` along the reverse of the positive bond `(μ, x)`**:
`π(V(μ,x))⁻¹ π_c(e^{-iBᵐ(μ,x)})⋯π_c(e^{-iB¹(μ,x)})`, the inverse of `UnitaryRep.linkTransportC`
(`UnitaryRep.linkTransportC_mul_inv`). -/
def linkTransportCInv (V : GField G n) (Bs : List (Fin 4 → Site n → Mat)) (μ : Fin 4)
    (x : Site n) : Matrix (Fin d) (Fin d) ℂ :=
  (π (V μ x)⁻¹ : Matrix (Fin d) (Fin d) ℂ) *
    (Bs.reverse.map fun B ↦ π.complexExp hG (-B μ x)).prod

/-- `(f a₁ ⋯ f aₘ)(g aₘ ⋯ g a₁) = 1` if `f a * g a = 1` for each `a`. -/
private theorem prod_map_mul_prod_map_reverse {ι M : Type*} [Monoid M] {f g : ι → M}
    (h : ∀ a, f a * g a = 1) : ∀ l : List ι, (l.map f).prod * (l.reverse.map g).prod = 1
  | [] => by simp
  | a :: l => by
    rw [List.map_cons, List.prod_cons, List.reverse_cons, List.map_append, List.prod_append,
      List.map_singleton, List.prod_singleton, mul_assoc, ← mul_assoc (l.map f).prod,
      prod_map_mul_prod_map_reverse h l, one_mul, h]

theorem linkTransportC_mul_inv (V : GField G n) (Bs : List (Fin 4 → Site n → Mat)) (μ : Fin 4)
    (x : Site n) : π.linkTransportC hG V Bs μ x * π.linkTransportCInv hG V Bs μ x = 1 := by
  have h (M : Matrix (Fin d) (Fin d) ℂ) :
      M * (π (V μ x) : Matrix (Fin d) (Fin d) ℂ) * (π (V μ x)⁻¹ : Matrix (Fin d) (Fin d) ℂ) =
        M := by
    rw [mul_assoc, ← Submonoid.coe_mul, ← map_mul, mul_inv_cancel, map_one, OneMemClass.coe_one,
      mul_one]
  simp only [linkTransportC, linkTransportCInv, ← mul_assoc, h]
  exact prod_map_mul_prod_map_reverse (M := Matrix (Fin d) (Fin d) ℂ)
    (f := fun B : Fin 4 → Site n → Mat ↦ π.complexExp hG (B μ x))
    (g := fun B ↦ π.complexExp hG (-B μ x))
    (fun B ↦ π.complexExp_mul_neg hG (B μ x)) Bs

theorem linkTransportCInv_mul (V : GField G n) (Bs : List (Fin 4 → Site n → Mat)) (μ : Fin 4)
    (x : Site n) : π.linkTransportCInv hG V Bs μ x * π.linkTransportC hG V Bs μ x = 1 := by
  have hQP : (Bs.reverse.map fun B ↦ π.complexExp hG (-B μ x)).prod *
      (Bs.map fun B ↦ π.complexExp hG (B μ x)).prod = 1 := by
    have := prod_map_mul_prod_map_reverse (M := Matrix (Fin d) (Fin d) ℂ)
      (f := fun B : Fin 4 → Site n → Mat ↦ π.complexExp hG (-B μ x))
      (g := fun B ↦ π.complexExp hG (B μ x))
      (fun B ↦ π.complexExp_neg_mul hG (B μ x)) Bs.reverse
    rw [List.reverse_reverse] at this
    exact this
  have e (a b c f : Matrix (Fin d) (Fin d) ℂ) : a * b * (c * f) = a * (b * c) * f := by
    simp only [mul_assoc]
  rw [linkTransportC, linkTransportCInv, e, hQP, mul_one, ← Submonoid.coe_mul, ← map_mul,
    inv_mul_cancel, map_one, OneMemClass.coe_one]

/-- **The transport of `π` along a bond at `e^{iB¹}⋯e^{iBᵐ}V`** ([WL] `lem:tensor-size`):
`UnitaryRep.linkTransportC` on a positive bond, `UnitaryRep.linkTransportCInv` on a negative one,
read at the positive bond which carries it (as `CoreLean.Config.val`). -/
def bondTransportC (V : GField G n) (Bs : List (Fin 4 → Site n → Mat)) (t : Bond n) :
    Matrix (Fin d) (Fin d) ℂ :=
  if t.pos then π.linkTransportC hG V Bs t.dir t.site
  else π.linkTransportCInv hG V Bs t.dir (t.site - unit n t.dir)

/-- **The transport along the reversed bond is the inverse**. -/
theorem bondTransportC_rev_mul (V : GField G n) (Bs : List (Fin 4 → Site n → Mat)) (t : Bond n) :
    π.bondTransportC hG V Bs t.rev * π.bondTransportC hG V Bs t = 1 := by
  obtain ⟨x, μ, s⟩ := t
  cases s
  · simpa [bondTransportC, Bond.rev, Bond.plus] using π.linkTransportC_mul_inv hG V Bs μ _
  · simpa [bondTransportC, Bond.rev, Bond.plus] using π.linkTransportCInv_mul hG V Bs μ x

theorem bondTransportC_mul_rev (V : GField G n) (Bs : List (Fin 4 → Site n → Mat)) (t : Bond n) :
    π.bondTransportC hG V Bs t * π.bondTransportC hG V Bs t.rev = 1 := by
  obtain ⟨x, μ, s⟩ := t
  cases s
  · simpa [bondTransportC, Bond.rev, Bond.plus] using π.linkTransportCInv_mul hG V Bs μ _
  · simpa [bondTransportC, Bond.rev, Bond.plus] using π.linkTransportC_mul_inv hG V Bs μ x

/-- **The transport of `π` along a path at the configuration `e^{iB¹}⋯e^{iBᵐ}V`** ([WL]
`lem:tensor-size`: the transports `π(𝐔(γ))` at `𝐔 = e^{iηH}e^{iηa'}U`): the ordered product of
the transports along its bonds (`UnitaryRep.bondTransportC`). -/
def transportC (V : GField G n) (Bs : List (Fin 4 → Site n → Mat)) (γ : List (Bond n)) :
    Matrix (Fin d) (Fin d) ℂ :=
  (γ.map (π.bondTransportC hG V Bs)).prod

@[simp]
theorem transportC_nil (V : GField G n) (Bs : List (Fin 4 → Site n → Mat)) :
    π.transportC hG V Bs [] = 1 :=
  rfl

@[simp]
theorem transportC_cons (V : GField G n) (Bs : List (Fin 4 → Site n → Mat)) (t : Bond n)
    (γ : List (Bond n)) :
    π.transportC hG V Bs (t :: γ) = π.bondTransportC hG V Bs t * π.transportC hG V Bs γ := by
  simp [transportC]

theorem transportC_append (V : GField G n) (Bs : List (Fin 4 → Site n → Mat))
    (γ δ : List (Bond n)) :
    π.transportC hG V Bs (γ ++ δ) = π.transportC hG V Bs γ * π.transportC hG V Bs δ := by
  simp [transportC]

/-- **The transport along the reversed path is the inverse**: `π_c(𝐔(γ⁻¹)) π_c(𝐔(γ)) = 1`. -/
theorem transportC_reverse_mul (V : GField G n) (Bs : List (Fin 4 → Site n → Mat))
    (γ : List (Bond n)) :
    π.transportC hG V Bs (γ.reverse.map Bond.rev) * π.transportC hG V Bs γ = 1 := by
  induction γ with
  | nil => simp
  | cons t γ ih =>
    rw [List.reverse_cons, List.map_append, transportC_append, transportC_cons, List.map_singleton,
      transportC_cons, transportC_nil, mul_one, mul_assoc, ← mul_assoc (π.bondTransportC hG V Bs _),
      bondTransportC_rev_mul, one_mul, ih]

/-! ### The moves read by a bond -/

/-- **The transport along a bond reads the moves at its positive bond only**: two lists of moves
with the same values at the positive bond `t.posCoord` which carries `t` give the same transport
along `t`. -/
theorem bondTransportC_congr (V : GField G n) {Bs Bs' : List (Fin 4 → Site n → Mat)} (t : Bond n)
    (h : Bs.map (fun B ↦ B t.posCoord.1 t.posCoord.2) =
      Bs'.map fun B ↦ B t.posCoord.1 t.posCoord.2) :
    π.bondTransportC hG V Bs t = π.bondTransportC hG V Bs' t := by
  obtain ⟨x, μ, _ | _⟩ := t
  · have h' := congrArg (fun l ↦ (l.reverse.map fun X ↦ π.complexExp hG (-X)).prod) h
    simp only [Bond.posCoord_mk_false, List.map_reverse, List.map_map, Function.comp_def] at h'
    simp only [bondTransportC, Bool.false_eq_true, ↓reduceIte, linkTransportCInv, List.map_reverse]
    rw [h']
  · have h' := congrArg (fun l ↦ (l.map (π.complexExp hG)).prod) h
    simp only [Bond.posCoord_mk_true, List.map_map] at h'
    simp only [bondTransportC, ↓reduceIte, linkTransportC]
    rw [show (fun B : Fin 4 → Site n → Mat ↦ π.complexExp hG (B μ x)) =
      π.complexExp hG ∘ fun B ↦ B μ x from rfl, h']

/-- **A zero move does not change the transport along a bond**: `π_c(e^{i0}) = 1`. -/
@[simp]
theorem bondTransportC_zero_cons (V : GField G n) (Bs : List (Fin 4 → Site n → Mat))
    (t : Bond n) : π.bondTransportC hG V (0 :: Bs) t = π.bondTransportC hG V Bs t := by
  obtain ⟨x, μ, _ | _⟩ := t <;>
    simp [bondTransportC, linkTransportC, linkTransportCInv, List.reverse_cons]

/-! ### Real moves -/

/-- The transport of `π` along a bond of a gauge field with values in `G`: `π(V(t))`. -/
private theorem bondTransportC_nil [NeZero n] (V : GField G n) (t : Bond n) :
    π.bondTransportC hG V [] t =
      (π ⟨V.toConfig.val t, V.val_mem t⟩ : Matrix (Fin d) (Fin d) ℂ) := by
  obtain ⟨x, μ, s⟩ := t
  cases s
  · simp only [bondTransportC, linkTransportCInv, Bool.false_eq_true, ↓reduceIte,
      List.reverse_nil, List.map_nil, List.prod_nil, mul_one]
    congr 2
  · simp only [bondTransportC, linkTransportC, ↓reduceIte, List.map_nil, List.prod_nil, one_mul]
    congr 2

/-- **Without moves the transport is `π(V(γ))`**. -/
theorem transportC_nil_left [NeZero n] (V : GField G n) (γ : List (Bond n)) :
    π.transportC hG V [] γ = (π (V.hol γ) : Matrix (Fin d) (Fin d) ℂ) := by
  induction γ with
  | nil => exact (congrArg Subtype.val (map_one π)).symm
  | cons t γ ih =>
    have e : V.hol (t :: γ) = ⟨V.toConfig.val t, V.val_mem t⟩ * V.hol γ :=
      Subtype.ext (by simp [GField.hol, Config.hol])
    rw [transportC_cons, ih, e, map_mul, Submonoid.coe_mul, bondTransportC_nil]

/-- **A last move with values in `𝔤` moves the gauge field**: the transport at
`e^{iB¹}⋯e^{iBᵐ}e^{iB}V` is that at `e^{iB¹}⋯e^{iBᵐ}V'` with `V' = e^{iB}V` (`GField.move`), by
`π_c(e^{iB}) = π(e^{iB})` (`UnitaryRep.complexExp_of_mem_lie`) and multiplicativity of `π`. -/
theorem transportC_append_singleton (V : GField G n) (Bs : List (Fin 4 → Site n → Mat))
    {B : Fin 4 → Site n → Mat} (hB : ∀ μ x, B μ x ∈ G.lie) (γ : List (Bond n)) :
    π.transportC hG V (Bs ++ [B]) γ = π.transportC hG (V.move B hB) Bs γ := by
  suffices h : π.bondTransportC hG V (Bs ++ [B]) = π.bondTransportC hG (V.move B hB) Bs by
    rw [transportC, transportC, h]
  funext ⟨x, μ, s⟩
  cases s
  · simp only [bondTransportC, linkTransportCInv, Bool.false_eq_true, ↓reduceIte,
      List.reverse_append, List.reverse_singleton, List.map_cons, List.singleton_append,
      List.prod_cons, ← mul_assoc]
    congr 1
    rw [π.complexExp_of_mem_lie hG (G.neg_mem_lie (hB _ _)), ← Submonoid.coe_mul, ← map_mul]
    congr 2
    refine Subtype.ext ?_
    simp [GField.coe_move_apply, expU_inv]
  · simp only [bondTransportC, linkTransportC, ↓reduceIte, List.map_append, List.map_singleton,
      List.prod_append, List.prod_singleton, mul_assoc]
    congr 1
    rw [π.complexExp_of_mem_lie hG (hB _ _), ← Submonoid.coe_mul, ← map_mul]
    rfl

/-- **For one move with values in `𝔤`, the transport is that of the moved gauge field**:
`π_c((e^{iB}V)(γ)) = π((e^{iB}V)(γ))`, the transport of `π` at upstream's moved configuration
`CoreLean.AverageHolo.moveC V B` (`GField.toConfig_move`). -/
theorem transportC_singleton [NeZero n] (V : GField G n) {B : Fin 4 → Site n → Mat}
    (hB : ∀ μ x, B μ x ∈ G.lie) (γ : List (Bond n)) :
    π.transportC hG V [B] γ = (π ((V.move B hB).hol γ) : Matrix (Fin d) (Fin d) ℂ) := by
  rw [← List.nil_append [B], transportC_append_singleton, transportC_nil_left]

/-! ### Analyticity in the moves -/

/-- **The transport is entire in the moves**: a product of the entire functions
`Bs ↦ π_c(e^{±iBʲ(b)})` (`UnitaryRep.analyticAt_complexExp`) and of constant matrices, for moves
`Bs = (B¹, …, Bᵐ)` indexed by `Fin m`. -/
theorem analyticAt_transportC [NeZero n] {m : ℕ} (V : GField G n) (γ : List (Bond n))
    (Bs₀ : Fin m → Fin 4 → Site n → Mat) :
    AnalyticAt ℂ (fun Bs : Fin m → Fin 4 → Site n → Mat ↦ π.transportC hG V (List.ofFn Bs) γ)
      Bs₀ := by
  have hev (j : Fin m) (μ : Fin 4) (x : Site n) :
      AnalyticAt ℂ (fun Bs : Fin m → Fin 4 → Site n → Mat ↦ Bs j μ x) Bs₀ :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Site n ↦ Mat) x).comp
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 ↦ Site n → Mat) μ).comp
        (ContinuousLinearMap.proj (R := ℂ)
          (φ := fun _ : Fin m ↦ Fin 4 → Site n → Mat) j))).analyticAt Bs₀
  have hprod (μ : Fin 4) (x : Site n) (ε : ℂ) (l : List (Fin m)) :
      AnalyticAt ℂ (fun Bs : Fin m → Fin 4 → Site n → Mat ↦
        (l.map fun j ↦ π.complexExp hG (ε • Bs j μ x)).prod) Bs₀ := by
    induction l with
    | nil => simpa using analyticAt_const
    | cons j l ih =>
      simp only [List.map_cons, List.prod_cons]
      exact ((π.analyticAt_complexExp hG _).comp
        ((hev j μ x).const_smul (c := ε))).mul ih
  induction γ with
  | nil => simpa using analyticAt_const
  | cons t γ ih =>
    simp only [transportC_cons]
    refine AnalyticAt.mul ?_ ih
    unfold bondTransportC linkTransportC linkTransportCInv
    split_ifs
    · simp only [List.ofFn_eq_map, List.map_map, Function.comp_def]
      refine AnalyticAt.mul ?_ analyticAt_const
      simpa using hprod t.dir t.site 1 (List.finRange m)
    · simp only [List.ofFn_eq_map, List.map_map, Function.comp_def, ← List.map_reverse]
      refine AnalyticAt.mul analyticAt_const ?_
      simpa using hprod t.dir (t.site - unit n t.dir) (-1) (List.finRange m).reverse

/-- **The transport along a holomorphic family of moves is analytic**: for a list of families
`z ↦ Bʲ(z)` of moves, each analytic at `z`, the transport at `e^{iB¹(z)}⋯e^{iBᵐ(z)}V` is analytic
at `z` (`UnitaryRep.analyticAt_transportC` composed with the families). -/
theorem analyticAt_transportC_comp [NeZero n] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (V : GField G n) (γ : List (Bond n))
    {Bs : List (E → Fin 4 → Site n → Mat)} {z : E} (hBs : ∀ B ∈ Bs, AnalyticAt ℂ B z) :
    AnalyticAt ℂ (fun z ↦ π.transportC hG V (Bs.map (· z)) γ) z := by
  simp_rw [← List.ofFn_getElem_eq_map]
  exact (π.analyticAt_transportC hG V γ _).comp
    (analyticAt_pi_iff.2 fun j ↦ hBs _ (List.getElem_mem _))

/-- **The transport along a bond is analytic at analytic moves**: for a list of families
`z ↦ Bʲ(z)` of moves, each analytic at `z`, the transport along `t` at `e^{iB¹(z)}⋯e^{iBᵐ(z)}V` is
analytic at `z` (`UnitaryRep.analyticAt_transportC_comp` along the path `[t]`). -/
theorem analyticAt_bondTransportC_comp [NeZero n] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (V : GField G n) (t : Bond n) {Bs : List (E → Fin 4 → Site n → Mat)}
    {z : E} (hBs : ∀ B ∈ Bs, AnalyticAt ℂ B z) :
    AnalyticAt ℂ (fun z ↦ π.bondTransportC hG V (Bs.map (· z)) t) z := by
  simpa [transportC_cons] using π.analyticAt_transportC_comp hG V [t] hBs

/-- **The transport along a holomorphic family of moves is holomorphic**: for a list of families
`z ↦ Bʲ(z)` of moves, each differentiable at `z`, the transport at `e^{iB¹(z)}⋯e^{iBᵐ(z)}V` is
differentiable at `z`. -/
theorem differentiableAt_transportC_comp [NeZero n] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (V : GField G n) (γ : List (Bond n))
    {Bs : List (E → Fin 4 → Site n → Mat)} {z : E} (hBs : ∀ B ∈ Bs, DifferentiableAt ℂ B z) :
    DifferentiableAt ℂ (fun z ↦ π.transportC hG V (Bs.map (· z)) γ) z := by
  simp_rw [← List.ofFn_getElem_eq_map]
  exact (π.analyticAt_transportC hG V γ _).differentiableAt.comp z
    (differentiableAt_pi.2 fun j ↦ hBs _ (List.getElem_mem _))

/-- **The transport along a family of moves holomorphic on a set is holomorphic there**. -/
theorem differentiableOn_transportC_comp [NeZero n] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (V : GField G n) (γ : List (Bond n))
    {Bs : List (E → Fin 4 → Site n → Mat)} {s : Set E} (hBs : ∀ B ∈ Bs, DifferentiableOn ℂ B s) :
    DifferentiableOn ℂ (fun z ↦ π.transportC hG V (Bs.map (· z)) γ) s := by
  simp_rw [← List.ofFn_getElem_eq_map]
  exact fun z hz ↦ (π.analyticAt_transportC hG V γ _).differentiableAt.comp_differentiableWithinAt
    z (differentiableWithinAt_pi.2 fun j ↦ hBs _ (List.getElem_mem _) z hz)

/-! ### Continuity in the gauge field and the moves -/

/-- **The transport is continuous in the gauge field and the moves jointly**, for moves
`(B¹, …, Bᵐ)` indexed by `Fin m`. -/
theorem continuous_transportC {m : ℕ} (γ : List (Bond n)) :
    Continuous fun p : GField G n × (Fin m → Fin 4 → Site n → Mat) ↦
      π.transportC hG p.1 (List.ofFn p.2) γ := by
  have hV (μ : Fin 4) (x : Site n) :
      Continuous fun p : GField G n × (Fin m → Fin 4 → Site n → Mat) ↦ p.1 μ x :=
    (continuous_apply x).comp ((continuous_apply μ).comp continuous_fst)
  have hB (j : Fin m) (μ : Fin 4) (x : Site n) :
      Continuous fun p : GField G n × (Fin m → Fin 4 → Site n → Mat) ↦ p.2 j μ x :=
    (continuous_apply x).comp ((continuous_apply μ).comp ((continuous_apply j).comp continuous_snd))
  refine continuous_list_prod γ fun t _ ↦ ?_
  obtain ⟨x, μ, s⟩ := t
  cases s
  · simp only [bondTransportC, linkTransportCInv, Bool.false_eq_true, ↓reduceIte,
      List.ofFn_eq_map, List.map_map, Function.comp_def, ← List.map_reverse]
    exact (π.continuous_toMatrix.comp (hV _ _).inv).mul
      (continuous_list_prod _ fun j _ ↦
        (π.continuous_complexExp hG).comp (hB j _ _).neg)
  · simp only [bondTransportC, linkTransportC, ↓reduceIte, List.ofFn_eq_map, List.map_map,
      Function.comp_def]
    exact (continuous_list_prod _ fun j _ ↦
      (π.continuous_complexExp hG).comp (hB j _ _)).mul
        (π.continuous_toMatrix.comp (hV _ _))

/-- **The transport along continuous families of a gauge field and moves is continuous**: for a
gauge field `z ↦ V(z)` and a list of moves `z ↦ Bʲ(z)`, all continuous,
`z ↦ π_c((e^{iB¹(z)}⋯e^{iBᵐ(z)}V(z))(γ))` is continuous (`UnitaryRep.continuous_transportC`). -/
theorem continuous_transportC_comp {Z : Type*} [TopologicalSpace Z] {V : Z → GField G n}
    (hV : Continuous V) {Bs : List (Z → Fin 4 → Site n → Mat)} (hBs : ∀ B ∈ Bs, Continuous B)
    (γ : List (Bond n)) :
    Continuous fun z ↦ π.transportC hG (V z) (Bs.map (· z)) γ := by
  have hB : Continuous fun z (j : Fin Bs.length) ↦ Bs[(j : ℕ)] z :=
    continuous_pi fun j ↦ hBs _ (List.getElem_mem _)
  simp_rw [← List.ofFn_getElem_eq_map]
  have := (π.continuous_transportC hG (m := Bs.length) γ).comp (hV.prodMk hB)
  exact this

/-! ### The size of the transports -/

/-- **The size of the transport along a bond, for any bound on the complexified exponential**: if
`‖π_c(e^{iX})‖ ≤ e^{f(X)}` on `𝔤^c` for an `f` even on `𝔤^c`, then for moves with values in
`𝔤^c` at the positive bond `t⁺ = t.posCoord` carrying `t`, `‖π_c(𝐔(t))‖ ≤ e^{Σ_j f(Bʲ(t⁺))}`,
multiplication by the unitary `π(g)` preserving the norm.
`UnitaryRep.norm_bondTransportC_le` and `UnitaryRep.norm_bondTransportC_le_add` are the cases
`f(X) = 2c_π‖X‖` and `f(X) = c_π(‖ℜX‖ + ‖ℑX‖)`. -/
theorem norm_bondTransportC_le_of_norm_complexExp_le (V : GField G n) {f : Mat → ℝ}
    (hf : ∀ X ∈ G.lieC, ‖π.complexExp hG X‖ ≤ Real.exp (f X))
    (hf_neg : ∀ X ∈ G.lieC, f (-X) = f X)
    {Bs : List (Fin 4 → Site n → Mat)} {t : Bond n}
    (hBs : ∀ B ∈ Bs, B t.posCoord.1 t.posCoord.2 ∈ G.lieC) :
    ‖π.bondTransportC hG V Bs t‖ ≤
      Real.exp (Bs.map fun B ↦ f (B t.posCoord.1 t.posCoord.2)).sum := by
  obtain ⟨x, μ, s⟩ := t
  cases s
  · simp only [Bond.posCoord_mk_false] at hBs ⊢
    simp only [bondTransportC, linkTransportCInv, Bool.false_eq_true, ↓reduceIte]
    rw [CStarRing.norm_coe_unitary_mul, ← List.sum_reverse, ← List.map_reverse]
    refine List.norm_prod_map_le_exp_sum norm_one_mat_le fun B hB ↦ ?_
    rw [← hf_neg _ (hBs B (List.mem_reverse.1 hB))]
    exact hf _ (AverageHolo.lieC_neg (hBs B (List.mem_reverse.1 hB)))
  · simp only [Bond.posCoord_mk_true] at hBs ⊢
    simp only [bondTransportC, linkTransportC, ↓reduceIte]
    rw [CStarRing.norm_mul_coe_unitary]
    exact List.norm_prod_map_le_exp_sum norm_one_mat_le fun B hB ↦ hf _ (hBs B hB)

/-- **The size of the transport along a path, for any bound on the complexified exponential**:
`‖π_c(𝐔(γ))‖ ≤ e^{Σ_{t ∈ γ} Σ_j f(Bʲ(t⁺))}` under the hypotheses of
`UnitaryRep.norm_bondTransportC_le_of_norm_complexExp_le` on the bonds of `γ`. -/
theorem norm_transportC_le_of_norm_complexExp_le (V : GField G n) {f : Mat → ℝ}
    (hf : ∀ X ∈ G.lieC, ‖π.complexExp hG X‖ ≤ Real.exp (f X))
    (hf_neg : ∀ X ∈ G.lieC, f (-X) = f X)
    {Bs : List (Fin 4 → Site n → Mat)} {γ : List (Bond n)}
    (hBs : ∀ t ∈ γ, ∀ B ∈ Bs, B t.posCoord.1 t.posCoord.2 ∈ G.lieC) :
    ‖π.transportC hG V Bs γ‖ ≤
      Real.exp (γ.map fun t ↦ (Bs.map fun B ↦ f (B t.posCoord.1 t.posCoord.2)).sum).sum :=
  List.norm_prod_map_le_exp_sum norm_one_mat_le fun t ht ↦
    π.norm_bondTransportC_le_of_norm_complexExp_le hG V hf hf_neg (hBs t ht)

/-- **The size of the transport along a bond** ([WL], the proof of `lem:tensor-size`:
`‖π(𝐔(b))‖ ≤ e^{c'_π η(|H(b)| + |a'(b)|)}`): for moves with values in `𝔤^c` at the positive bond
`t⁺ = t.posCoord` carrying `t`, `‖π_c(𝐔(t))‖ ≤ e^{2c_π Σ_j ‖Bʲ(t⁺)‖}`, from
`‖π_c(e^{iX})‖ ≤ e^{2c_π‖X‖}` (`UnitaryRep.norm_complexExp_le`). -/
theorem norm_bondTransportC_le (V : GField G n) {Bs : List (Fin 4 → Site n → Mat)} {t : Bond n}
    (hBs : ∀ B ∈ Bs, B t.posCoord.1 t.posCoord.2 ∈ G.lieC) :
    ‖π.bondTransportC hG V Bs t‖ ≤
      Real.exp (2 * π.repConst * (Bs.map fun B ↦ ‖B t.posCoord.1 t.posCoord.2‖).sum) := by
  rw [← List.sum_map_mul_left]
  exact π.norm_bondTransportC_le_of_norm_complexExp_le hG V
    (fun X hX ↦ π.norm_complexExp_le hG hX) (fun X _ ↦ by rw [norm_neg]) hBs

/-- **The size of the transport along a bond, by the real and imaginary parts of the moves**
([WL], the proof of `lem:tensor-size`, with `‖π_*(X)‖ ≤ c_π(‖X₁‖ + ‖X₂‖)`): for moves with values
in `𝔤^c` at `t⁺`, `‖π_c(𝐔(t))‖ ≤ e^{c_π Σ_j (‖ℜBʲ(t⁺)‖ + ‖ℑBʲ(t⁺)‖)}`
(`UnitaryRep.norm_complexExp_le_add`). -/
theorem norm_bondTransportC_le_add (V : GField G n) {Bs : List (Fin 4 → Site n → Mat)}
    {t : Bond n} (hBs : ∀ B ∈ Bs, B t.posCoord.1 t.posCoord.2 ∈ G.lieC) :
    ‖π.bondTransportC hG V Bs t‖ ≤ Real.exp (π.repConst * (Bs.map fun B ↦
      ‖(ℜ (B t.posCoord.1 t.posCoord.2) : Mat)‖ +
        ‖(ℑ (B t.posCoord.1 t.posCoord.2) : Mat)‖).sum) := by
  rw [← List.sum_map_mul_left]
  exact π.norm_bondTransportC_le_of_norm_complexExp_le hG V
    (fun X hX ↦ π.norm_complexExp_le_add hG hX) (fun X _ ↦ by simp [map_neg]) hBs

/-- **The size of the transport along a path**: for moves with values in `𝔤^c` on the bonds of
`γ`, `‖π_c(𝐔(γ))‖ ≤ e^{2c_π Σ_{t ∈ γ} Σ_j ‖Bʲ(t⁺)‖}`, `t⁺` the positive bond carrying `t`.  Only
the values of the moves on the bonds of `γ` enter. -/
theorem norm_transportC_le (V : GField G n) {Bs : List (Fin 4 → Site n → Mat)}
    {γ : List (Bond n)} (hBs : ∀ t ∈ γ, ∀ B ∈ Bs, B t.posCoord.1 t.posCoord.2 ∈ G.lieC) :
    ‖π.transportC hG V Bs γ‖ ≤ Real.exp (2 * π.repConst *
      (γ.map fun t ↦ (Bs.map fun B ↦ ‖B t.posCoord.1 t.posCoord.2‖).sum).sum) := by
  simp_rw [← List.sum_map_mul_left]
  exact π.norm_transportC_le_of_norm_complexExp_le hG V
    (fun X hX ↦ π.norm_complexExp_le hG hX) (fun X _ ↦ by rw [norm_neg]) hBs

/-- **The size of the transport along a path, by the real and imaginary parts of the moves**:
`‖π_c(𝐔(γ))‖ ≤ e^{c_π Σ_{t ∈ γ} Σ_j (‖ℜBʲ(t⁺)‖ + ‖ℑBʲ(t⁺)‖)}`. -/
theorem norm_transportC_le_add (V : GField G n) {Bs : List (Fin 4 → Site n → Mat)}
    {γ : List (Bond n)} (hBs : ∀ t ∈ γ, ∀ B ∈ Bs, B t.posCoord.1 t.posCoord.2 ∈ G.lieC) :
    ‖π.transportC hG V Bs γ‖ ≤ Real.exp (π.repConst * (γ.map fun t ↦ (Bs.map fun B ↦
      ‖(ℜ (B t.posCoord.1 t.posCoord.2) : Mat)‖ +
        ‖(ℑ (B t.posCoord.1 t.posCoord.2) : Mat)‖).sum).sum) := by
  simp_rw [← List.sum_map_mul_left]
  exact π.norm_transportC_le_of_norm_complexExp_le hG V
    (fun X hX ↦ π.norm_complexExp_le_add hG hX) (fun X _ ↦ by simp [map_neg]) hBs

/-- **The size of the transport along a path, with a bound on the moves along it** ([WL]
`lem:tensor-size`: `e^{c'_π‖a'‖_∞|I(G)|}`, the sup over the bonds of the path): if
`Σ_j ‖Bʲ(t⁺)‖ ≤ a` on the bonds `t` of `γ`, then `‖π_c(𝐔(γ))‖ ≤ e^{2c_π a |γ|}`, `|γ|` the number
of bonds of `γ`. -/
theorem norm_transportC_le_of_forall_le (V : GField G n) {Bs : List (Fin 4 → Site n → Mat)}
    {γ : List (Bond n)} (hBs : ∀ t ∈ γ, ∀ B ∈ Bs, B t.posCoord.1 t.posCoord.2 ∈ G.lieC) {a : ℝ}
    (ha : ∀ t ∈ γ, (Bs.map fun B ↦ ‖B t.posCoord.1 t.posCoord.2‖).sum ≤ a) :
    ‖π.transportC hG V Bs γ‖ ≤ Real.exp (2 * π.repConst * a * γ.length) := by
  refine (π.norm_transportC_le hG V hBs).trans (Real.exp_le_exp.2 ?_)
  rw [mul_assoc (2 * π.repConst) a]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg zero_le_two π.repConst_nonneg)
  have := List.sum_le_length_nsmul _ a fun y hy ↦ by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hy
    exact ha t ht
  rwa [List.length_map, nsmul_eq_mul, mul_comm] at this

/-- **The size of the transport along a path, with global bounds on the moves**: for moves with
values in `𝔤^c`, `‖π_c(𝐔(γ))‖ ≤ e^{2c_π (Σ_j ‖Bʲ‖) |γ|}`, `‖Bʲ‖` the supremum of the operator
norms of `Bʲ`. -/
theorem norm_transportC_le_sum_norm [NeZero n] (V : GField G n) {Bs : List (Fin 4 → Site n → Mat)}
    (hBs : ∀ B ∈ Bs, ∀ μ x, B μ x ∈ G.lieC) (γ : List (Bond n)) :
    ‖π.transportC hG V Bs γ‖ ≤
      Real.exp (2 * π.repConst * (Bs.map fun B ↦ ‖B‖).sum * γ.length) :=
  π.norm_transportC_le_of_forall_le hG V (fun _ _ B hB ↦ hBs B hB _ _) fun _ _ ↦
    List.sum_le_sum fun B _ ↦ (norm_le_pi_norm (B _) _).trans (norm_le_pi_norm B _)

end UnitaryRep

end WilsonLoop

end CoreLean
