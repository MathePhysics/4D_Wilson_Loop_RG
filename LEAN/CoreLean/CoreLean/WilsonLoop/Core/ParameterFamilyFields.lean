module

public import CoreLean.GWC5
public import CoreLean.WilsonLoop.Core.ParameterFamilies

/-!
# The functions with parameters of a sequence of domains, about a centre

Core `def:parameter-operators`(ii) forms the function `𝓗(s; 𝔟)` of the fluctuation with the
operators with parameters of a sequence.  The fields of the chain (`def:chain-fields`) are such
functions for three sequences, about a centre, at a general quadruple.  This file defines them for
any sequence with `ParameterFamilies` and proves what the chain uses: they depend on the quadruple
on the set `Y(σ)` of the centre and of the cubes with a parameter only, and they are covariant.

## Main definitions

For the families `E`, a centre `Y_c`, a finite set `σ` of cubes, parameters `s` (read on `σ`, and
zero on the other cubes), and a quadruple `Φ = (U, K, ψ, p)`:

* `ParameterFamilies.region`: the set `Y_c ∪ ⋃σ`, whose sites are `Y(σ)`.
* `ParameterFamilies.sourceSolution`: `𝓗_𝔧(s; 𝔟)`, the function in which the source `G̃(s)𝐉` of the
  fixed-point map is replaced by `G̃(s)𝔧` (`def:chain-fields`, the third field).
* `ParameterFamilies.solution`: `𝓗(s; 𝔟)`, the case `𝔧 = 𝐉 = D^*K + Dψ + p`.
* `ParameterFamilies.field`: `𝓗°(s; 𝔟) = 𝓗(s; 𝔟) - 𝓗(s; 0)` (`eq:chain-field`).
* `ParameterFamilies.IsDefinedAt`: the parameters and the quadruple are those of
  `prop:parameter-field`.
* `ParameterFamilies.IsSmallData`, `ParameterFamilies.IsSmallSource`: the smallness of its (iii),
  (vii).

## Main statements

* `ParameterFamilies.field_congr`, `ParameterFamilies.sourceSolution_congr`: the functions depend on
  the quadruple on `Y(σ)`, on the parameters of `σ`, and on the data and the source there, only
  (Core `prop:parameter-field`(iv), (vii); after `def:chain-fields`: "depends on the pair in the
  union of `σ` and of the centre only").
* `ParameterFamilies.solution_eq_of_eqOn_zSigma`: they read the data at the bonds which begin in
  `Z(σ)` only.
* `ParameterFamilies.field_gauge`, `ParameterFamilies.sourceSolution_gauge`: they are covariant
  under the complex gauge transformations between admissible quadruples
  (`prop:parameter-field`(vi), (vii)).
* `ParameterFamilies.field_apply_eq_zero`, `ParameterFamilies.sourceSolution_apply_eq_zero`: they
  vanish off `Y(σ)`.

## Implementation notes

* **The quadruple.**  The functions are defined at a quadruple, not only at the pair `(U, 𝐉)`: the
  local domains of `prop:parameter-field` read `K`, `ψ` and `p`, and the pairs of the chain are
  given in divergence form.  The admissibility is upstream's (`WalkFamilies.Admissible`, `QXT`), as
  in the hypotheses of `prop:parameter-field`.
* **The parameters** satisfy `|s(Δ)| < exp κ`; the Core has `≤`.

## References

* Core `def:parameter-operators`(ii), `prop:parameter-field`, `def:chain-fields`, `eq:chain-field`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.ParameterFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal WalkFamilies

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {T : SeqDom} {m n : ℕ} {κ : ℝ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Fine" => Form1 N (SequenceAverages.N0 T)
local notation "Torus" => Tor (ellT T.L T.mT)
local notation "Row" => LBond T → Mat

/-! ### The functions -/

variable (T m n) in
/-- **The set `Y_c ∪ ⋃σ`** of the centre and of the cubes of `σ` (Core
`def:parameter-operators`(i)): its sites are `Y(σ)` (`ParameterFamilies.ySigma_eq`). -/
def region (Yc : Set Torus) (σ : Finset Torus) : Set Torus :=
  Yc ∪ ⋃ c ∈ (σ : Set Torus), cell (piSide (S := T) m n) c

/-- The sites of the set `Y_c ∪ ⋃σ` are `Y(σ)`. -/
theorem ySigma_eq (Yc : Set Torus) (σ : Finset Torus) :
    YSigma (S := T) m n Yc σ = T.ef ⁻¹' region T m n Yc σ := rfl

section Defs

variable (E : ParameterFamilies T hG m n κ) (Yc : Set (Tor (ellT T.L T.mT)))
  (σ : Finset (Tor (ellT T.L T.mT))) (s : Tor (ellT T.L T.mT) → ℂ) (Φ : Quad T N)

/-- **The triple of the operators with parameters** `(H(s), H₀(s), G̃(s))` on `Z(σ)` (Core
`def:parameter-operators`(ii)), for the parameters `s` on `σ`, zero on the other cubes. -/
def operators : RetainedTripleSetOperators hG (ZSigma E.hD m n Yc σ) :=
  paramTripleOps hG (ZSigma E.hD m n Yc σ) m n Yc E.ωH E.KH E.ω₀ E.K₀ E.ωT E.KT
    (extendParam σ fun c ↦ s c) Φ

/-- **The source term `G̃(s)𝔧`** of the fixed-point map (Core `eq:fixed-point-maps`,
`def:chain-fields`). -/
def force (𝔧 : Fine) : retainedTripleFineSpace hG (ZSigma E.hD m n Yc σ) :=
  (E.operators Yc σ s Φ).green (retainedTripleCompress hG _ 𝔧)

/-- **The function `𝓗_𝔧(s; 𝔟)` with the source `𝔧`** (Core `def:chain-fields`, the third field):
that of `def:parameter-operators`(ii) in which `G̃(s)𝐉` is replaced by `G̃(s)𝔧`. -/
def sourceSolution (𝔧 : Fine) (𝔟 : Row) :
    retainedTripleFineSpace hG (ZSigma E.hD m n Yc σ) :=
  paramFieldSrc hG m n Yc σ E.ωH E.KH E.ω₀ E.K₀ E.ωT E.KT E.a₃ E.a₅
    (extendParam σ fun c ↦ s c) Φ (rowsOf _ 𝔟) (E.force Yc σ s Φ 𝔧)

/-- **The function of the fluctuation with parameters** `𝓗(s; 𝔟)` (Core
`def:parameter-operators`(ii)).  It is the function of the families `E`; it is that of the Core,
with the operators `H(s)`, `H₀(s)`, `G̃(s)`, for families with
`LocalisationWalkConstants.IsSupplied`. -/
def solution (𝔟 : Row) : retainedTripleFineSpace hG (ZSigma E.hD m n Yc σ) :=
  E.sourceSolution Yc σ s Φ Φ.J 𝔟

/-- **The function `𝓗°(s; 𝔟) = 𝓗(s; 𝔟) - 𝓗(s; 0)`** (Core `eq:chain-field`). -/
def field (𝔟 : Row) : Fine :=
  (E.solution Yc σ s Φ 𝔟).val - (E.solution Yc σ s Φ 0).val

/-- **The parameters and the quadruple of Core `prop:parameter-field`**: `σ` is a set of cubes which
carry a parameter for the centre `Y_c`, the parameters are bounded by `exp κ` there, and the
quadruple has values in `𝔤ᶜ` and is admissible on `Y(σ)` for the local domains `𝔔_X`. -/
structure IsDefinedAt : Prop where
  /-- The cubes of `σ` are cubes of parameters: they do not lie in the centre. -/
  cells : (σ : Set Torus) ⊆ paramCubes (S := T) m n Yc
  /-- The parameters on `σ` are bounded by `exp κ`. -/
  norm_lt : ∀ c ∈ σ, ‖s c‖ < Real.exp κ
  /-- The entries `K`, `ψ` and `p` have values in `𝔤ᶜ`. -/
  lie : LieCQuad (S := T) G (0, Φ.K, Φ.ψ, Φ.p)
  /-- The two-form `K` is antisymmetric. -/
  skew : ∀ μ ν x, Φ.K μ ν x = -Φ.K ν μ x
  /-- The quadruple is admissible on `Y(σ)`. -/
  adm : WalkFamilies.Admissible E.hD E.RW
    (QXT (hM := E.hM) (hR := E.hR) G E.ccube E.cE E.RX E.γ E.β) (YSigma (S := T) m n Yc σ) Φ

/-- **Small data on the rows of `Z(σ)`** (Core `prop:parameter-field`(iii)): with values in `𝔤ᶜ` and
`a e^{112κ}‖𝔟‖ ≤ c₁₂`, with `a = 1` for the function and `a = 16` for its covariance. -/
structure IsSmallData (a : ℝ) (𝔟 : Row) : Prop where
  /-- The data have values in `𝔤ᶜ` on the rows of `Z(σ)`. -/
  mem : ∀ c : LBond T, c.1.2.1 ∈ ZSigma E.hD m n Yc σ → 𝔟 c ∈ G.lieC
  /-- The bound of the data. -/
  le : a * Real.exp (112 * κ) * retainedTripleSetLayerNorm (ZSigma E.hD m n Yc σ) (fun _ ↦ 1)
    (rowsOf _ 𝔟) ≤ E.c₁₂

/-- **Small data and a small source term** (Core `prop:parameter-field`(vii)): the data have values
in `𝔤ᶜ` and `a e^{112κ}(‖𝔟‖ + ‖G̃(s)𝔧‖) ≤ c₁₂`, with `a = 1` for the function and `a = 16` for its
covariance. -/
structure IsSmallSource (a : ℝ) (𝔧 : Fine) (𝔟 : Row) : Prop where
  /-- The data have values in `𝔤ᶜ` on the rows of `Z(σ)`. -/
  mem : ∀ c : LBond T, c.1.2.1 ∈ ZSigma E.hD m n Yc σ → 𝔟 c ∈ G.lieC
  /-- The bound of the data and of the source term. -/
  le : a * Real.exp (112 * κ) * (retainedTripleSetLayerNorm (ZSigma E.hD m n Yc σ) (fun _ ↦ 1)
    (rowsOf _ 𝔟) + landauFieldNorm Φ.U (fun _ ↦ 1) (E.force Yc σ s Φ 𝔧).val) ≤ E.c₁₂

end Defs

variable {E : ParameterFamilies T hG m n κ} {Yc : Set (Tor (ellT T.L T.mT))}
  {σ : Finset (Tor (ellT T.L T.mT))} {s s' : Tor (ellT T.L T.mT) → ℂ} {Φ Φ' : Quad T N}
  {𝔧 𝔧' : Form1 N (SequenceAverages.N0 T)} {𝔟 𝔟' : LBond T → Matrix (Fin N) (Fin N) ℂ}

omit [NeZero N] in
/-- A quadruple is a move of its configuration by the zero form. -/
theorem _root_.CoreLean.WalkFamilies.Quad.move_zero_eq (Φ : Quad T N) :
    Quad.move (S := T) Φ.U (0, Φ.K, Φ.ψ, Φ.p) = Φ := by
  simp only [Quad.move, smul_zero, RelativeAverage.moveC_zero]

/-! ### The support -/

variable {hM : 12 ≤ T.L ^ T.mM} {hR : 12 * T.L ≤ T.R} {Ω : Set (Tor (ellT T.L T.mT))}
  {hD : GridDirichlet T hM hR Ω}

/-- The points of `Z(σ)` lie in `Y_c ∪ ⋃σ`. -/
theorem zSigma_subset_region : ZSigma hD m n Yc σ ⊆ region T m n Yc σ := by
  rintro _ ⟨q, -, hq, x, hx, rfl⟩
  exact hq (enl_mono q (by norm_num) hx)

/-- A form on `Z(σ)` vanishes on the bonds which begin off `Y(σ)`. -/
theorem apply_eq_zero_of_notMem_region
    (A : retainedTripleFineSpace hG (ZSigma hD m n Yc σ)) {x : Site (SequenceAverages.N0 T)}
    (hx : T.ef x ∉ region T m n Yc σ) (μ : Fin 4) : A.val μ x = 0 := by
  by_contra h
  exact hx (zSigma_subset_region (space_ne_zero_mem A h))

private theorem formP_region (A : retainedTripleFineSpace hG (ZSigma hD m n Yc σ)) :
    formP (region T m n Yc σ) A.val = A.val := by
  funext μ x
  unfold formP
  split
  · rfl
  · next h => exact (apply_eq_zero_of_notMem_region A h μ).symm

/-- **The function `𝓗_𝔧(s; 𝔟)` vanishes off `Y(σ)`** (Core `prop:parameter-field`(iii)). -/
theorem sourceSolution_apply_eq_zero {x : Site (SequenceAverages.N0 T)}
    (hx : T.ef x ∉ region T m n Yc σ) (μ : Fin 4) : (E.sourceSolution Yc σ s Φ 𝔧 𝔟).val μ x = 0 :=
  apply_eq_zero_of_notMem_region _ hx μ

/-- **The function `𝓗°(s; 𝔟)` vanishes off `Y(σ)`** (Core `prop:parameter-field`(iii)). -/
theorem field_apply_eq_zero {x : Site (SequenceAverages.N0 T)} (hx : T.ef x ∉ region T m n Yc σ)
    (μ : Fin 4) : E.field Yc σ s Φ 𝔟 μ x = 0 := by
  rw [field, Pi.sub_apply, Pi.sub_apply, apply_eq_zero_of_notMem_region _ hx,
    apply_eq_zero_of_notMem_region _ hx, sub_zero]

/-! ### The dependence on the quadruple -/

/-- The parameters off `σ` are not read. -/
theorem extendParam_congr (h : ∀ c ∈ σ, s c = s' c) :
    extendParam σ (fun c ↦ s c) = extendParam σ fun c ↦ s' c :=
  congrArg (extendParam σ) (funext fun c ↦ h c c.prop)

private theorem norm_zero_le (Z : Set Torus) (𝔟 : Row) :
    retainedTripleSetLayerNorm Z (fun _ ↦ 1) (rowsOf Z (0 : Row)) ≤
      retainedTripleSetLayerNorm Z (fun _ ↦ 1) (rowsOf Z 𝔟) := by
  refine Real.sSup_le ?_ (retainedTripleSetLayerNorm_nonneg _ _ (fun _ ↦ zero_le_one) _)
  rintro _ ⟨c, rfl⟩
  rw [rowsOf, Pi.zero_apply, norm_zero, mul_zero]
  exact retainedTripleSetLayerNorm_nonneg _ _ (fun _ ↦ zero_le_one) _

/-- Zero data are small where some data are. -/
theorem IsSmallData.zero {a : ℝ} (ha : 0 ≤ a) (h : E.IsSmallData Yc σ a 𝔟) :
    E.IsSmallData Yc σ a 0 where
  mem _ _ := (G.lieCSubmodule hG).zero_mem
  le := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) h.le
    exact norm_zero_le _ 𝔟

private theorem splitBy_region {RW : ℕ} : SplitBy (hD := hD) (RW := RW) (YSigma (S := T) m n Yc σ)
    (T.ef ⁻¹' region T m n Yc σ) := fun _ _ _ _ h ↦ Or.inl h

omit [NeZero N] in
private theorem rowsOf_congr (h : ∀ c : LBond T, c.val.2.1 ∈ region T m n Yc σ → 𝔟 c = 𝔟' c) :
    rowsOf (ZSigma hD m n Yc σ) 𝔟 = rowsOf (ZSigma hD m n Yc σ) 𝔟' :=
  funext fun c ↦ h _ (zSigma_subset_region c.prop)

/-- **The function `𝓗(s; 𝔟)` depends on the quadruple on `Y(σ)` only**, on the parameters of `σ`,
and on the data at the bonds which begin in `Y(σ)` (Core `prop:parameter-field`(iv)). -/
theorem solution_congr (h : E.IsDefinedAt Yc σ s Φ) (h' : E.IsDefinedAt Yc σ s' Φ')
    (hΦ : Φ.EqOn Φ' (YSigma (S := T) m n Yc σ)) (hs : ∀ c ∈ σ, s c = s' c)
    (h𝔟 : E.IsSmallData Yc σ 1 𝔟) (h𝔟' : E.IsSmallData Yc σ 1 𝔟')
    (hbb : ∀ c : LBond T, c.val.2.1 ∈ region T m n Yc σ → 𝔟 c = 𝔟' c) :
    (E.solution Yc σ s Φ 𝔟).val = (E.solution Yc σ s' Φ' 𝔟').val := by
  have hc := E.pf Yc σ h.cells Φ.U (fun c ↦ s c) _ h.lie h.skew
  rw [Quad.move_zero_eq] at hc
  have h4 := (hc h.adm fun c ↦ h.norm_lt c c.prop).2.2.2.1 (region T m n Yc σ) Φ'.U (fun c ↦ s' c) _
    h'.lie h'.skew
  rw [Quad.move_zero_eq] at h4
  have h5 := h4 h'.adm (fun c ↦ h'.norm_lt c c.prop) splitBy_region hΦ
    (fun c _ _ ↦ by rw [extendParam_congr hs]) (rowsOf _ 𝔟) (rowsOf _ 𝔟')
    (fun c ↦ h𝔟.mem _ c.prop) (fun c ↦ h𝔟'.mem _ c.prop) (by simpa using h𝔟.le)
    (by simpa using h𝔟'.le) (by rw [rowsOf_congr hbb])
  rw [← formP_region (E.solution Yc σ s Φ 𝔟), ← formP_region (E.solution Yc σ s' Φ' 𝔟')]
  exact h5.symm

/-- **The function `𝓗°(s; 𝔟)` depends on the quadruple on `Y(σ)` only** (Core
`prop:parameter-field`(iv), and after `def:chain-fields`). -/
theorem field_congr (h : E.IsDefinedAt Yc σ s Φ) (h' : E.IsDefinedAt Yc σ s' Φ')
    (hΦ : Φ.EqOn Φ' (YSigma (S := T) m n Yc σ)) (hs : ∀ c ∈ σ, s c = s' c)
    (h𝔟 : E.IsSmallData Yc σ 1 𝔟) (h𝔟' : E.IsSmallData Yc σ 1 𝔟')
    (hbb : ∀ c : LBond T, c.val.2.1 ∈ region T m n Yc σ → 𝔟 c = 𝔟' c) :
    E.field Yc σ s Φ 𝔟 = E.field Yc σ s' Φ' 𝔟' := by
  rw [field, field, solution_congr h h' hΦ hs h𝔟 h𝔟' hbb,
    solution_congr h h' hΦ hs (h𝔟.zero zero_le_one) (h𝔟'.zero zero_le_one) fun _ _ ↦ rfl]

/-- **The function `𝓗_𝔧(s; 𝔟)` reads the data at the bonds which begin in `Z(σ)` only** (Core
`def:parameter-operators`(ii): the data `𝔟` enter the fixed-point map as a row of `Z(σ)`).  Unlike
`sourceSolution_congr`, this needs neither the admissibility of the quadruple nor small data. -/
theorem sourceSolution_eq_of_eqOn_zSigma
    (h : ∀ c : LBond T, c.val.2.1 ∈ ZSigma E.hD m n Yc σ → 𝔟 c = 𝔟' c) :
    E.sourceSolution Yc σ s Φ 𝔧 𝔟 = E.sourceSolution Yc σ s Φ 𝔧 𝔟' := by
  have : rowsOf (ZSigma E.hD m n Yc σ) 𝔟 = rowsOf (ZSigma E.hD m n Yc σ) 𝔟' :=
    funext fun c ↦ h c.val c.prop
  simp only [sourceSolution, this]

/-- **The function `𝓗(s; 𝔟)` reads the data at the bonds which begin in `Z(σ)` only** (Core
`def:parameter-operators`(ii)). -/
theorem solution_eq_of_eqOn_zSigma
    (h : ∀ c : LBond T, c.val.2.1 ∈ ZSigma E.hD m n Yc σ → 𝔟 c = 𝔟' c) :
    E.solution Yc σ s Φ 𝔟 = E.solution Yc σ s Φ 𝔟' :=
  sourceSolution_eq_of_eqOn_zSigma h

/-- **The function `𝓗°(s; 𝔟)` reads the data at the bonds which begin in `Z(σ)` only** (Core
`def:parameter-operators`(ii), `eq:chain-field`). -/
theorem field_eq_of_eqOn_zSigma
    (h : ∀ c : LBond T, c.val.2.1 ∈ ZSigma E.hD m n Yc σ → 𝔟 c = 𝔟' c) :
    E.field Yc σ s Φ 𝔟 = E.field Yc σ s Φ 𝔟' := by
  rw [field, field, solution_eq_of_eqOn_zSigma h]

/-- The walks whose terms enter the operators with parameters run in `Y(σ)` (Core
`lem:walk-expansion-parameters`(ii)). -/
theorem IsDefinedAt.walk_subset (h : E.IsDefinedAt Yc σ s Φ) (i : E.IT)
    (hi : walkParam m n Yc (extendParam σ fun c ↦ s c) (E.ωT i) ≠ 0) :
    (E.ωT i).X ⊆ YSigma (S := T) m n Yc σ :=
  X_sub_YSigma_of_ne E.le_top (piSide_pos m n) (pf_params (m := m) (n := n) (Yc := Yc)
    (t := fun c : σ ↦ s c) fun c ↦ h.norm_lt c c.prop).2 _ hi

/-- The operator `G̃(s)` is the sum of the terms of its family (Core `def:parameter-operators`(ii),
`prop:parameter-field`(ii)). -/
theorem IsDefinedAt.green_apply (h : E.IsDefinedAt Yc σ s Φ)
    (g : retainedTripleFineSpace hG (ZSigma E.hD m n Yc σ)) :
    ((E.operators Yc σ s Φ).green g).val =
      opParam m n Yc E.ωT E.KT (extendParam σ fun c ↦ s c) Φ (0, 0, g.val) := by
  have hc := E.pf Yc σ h.cells Φ.U (fun c ↦ s c) _ h.lie h.skew
  rw [Quad.move_zero_eq] at hc
  exact (hc h.adm fun c ↦ h.norm_lt c c.prop).1.2.2.1 g

/-- **The source term `G̃(s)𝔧` depends on the quadruple and on `𝔧` on `Y(σ)` only** (Core
`lem:walk-expansion-parameters`, `prop:parameter-field`(iv)). -/
theorem force_congr (h : E.IsDefinedAt Yc σ s Φ) (h' : E.IsDefinedAt Yc σ s' Φ')
    (hΦ : Φ.EqOn Φ' (YSigma (S := T) m n Yc σ)) (hs : ∀ c ∈ σ, s c = s' c)
    (hj : ∀ μ x, T.ef x ∈ region T m n Yc σ → 𝔧 μ x = 𝔧' μ x) :
    E.force Yc σ s Φ 𝔧 = E.force Yc σ s' Φ' 𝔧' := by
  have hg : retainedTripleCompress hG (ZSigma E.hD m n Yc σ) 𝔧 =
      retainedTripleCompress hG (ZSigma E.hD m n Yc σ) 𝔧' := by
    refine Subtype.ext (funext fun μ ↦ funext fun x ↦ ?_)
    by_cases hx : T.ef x ∈ region T m n Yc σ
    · change (SequenceOperators.bondsOf _ μ).indicator (fun y ↦ piProj hG (𝔧 μ y)) x =
        (SequenceOperators.bondsOf _ μ).indicator (fun y ↦ piProj hG (𝔧' μ y)) x
      simp only [Set.indicator, hj μ x hx]
    · rw [apply_eq_zero_of_notMem_region _ hx, apply_eq_zero_of_notMem_region _ hx]
  refine Subtype.ext ?_
  rw [force, force, h.green_apply, h'.green_apply, ← hg, ← formP_region, ← divP_zero_zero]
  exact opParam_congr_C E.famT _ _ (fun X f hX ↦ divP_rest_out E.β _ X hX f) E.le_top
    splitBy_region (fun c _ _ ↦ by rw [extendParam_congr hs]) hΦ
    (fun i hi ↦ ⟨h.walk_subset i hi, h.adm.mono (h.walk_subset i hi)⟩)
    (fun i hi ↦ ⟨h'.walk_subset i hi, h'.adm.mono (h'.walk_subset i hi)⟩) _

/-- **The function `𝓗_𝔧(s; 𝔟)` depends on the quadruple on `Y(σ)` only**, on the parameters of `σ`,
and on the data and the source there (Core `prop:parameter-field`(iv), (vii)). -/
theorem sourceSolution_congr (h : E.IsDefinedAt Yc σ s Φ) (h' : E.IsDefinedAt Yc σ s' Φ')
    (hΦ : Φ.EqOn Φ' (YSigma (S := T) m n Yc σ)) (hs : ∀ c ∈ σ, s c = s' c)
    (hj : ∀ μ x, T.ef x ∈ region T m n Yc σ → 𝔧 μ x = 𝔧' μ x)
    (h𝔟 : E.IsSmallSource Yc σ s Φ 1 𝔧 𝔟) (h𝔟' : E.IsSmallSource Yc σ s' Φ' 1 𝔧' 𝔟')
    (hbb : ∀ c : LBond T, c.val.2.1 ∈ region T m n Yc σ → 𝔟 c = 𝔟' c) :
    (E.sourceSolution Yc σ s Φ 𝔧 𝔟).val = (E.sourceSolution Yc σ s' Φ' 𝔧' 𝔟').val := by
  have hc := E.pf Yc σ h.cells Φ.U (fun c ↦ s c) _ h.lie h.skew
  rw [Quad.move_zero_eq] at hc
  have h4 := (hc h.adm fun c ↦ h.norm_lt c c.prop).2.2.2.2.2.2.1.2.2.2.1 (region T m n Yc σ) Φ'.U
    (fun c ↦ s' c) _ h'.lie h'.skew
  rw [Quad.move_zero_eq] at h4
  have h5 := h4 h'.adm (fun c ↦ h'.norm_lt c c.prop) splitBy_region hΦ
    (fun c _ _ ↦ by rw [extendParam_congr hs]) (rowsOf _ 𝔟) (rowsOf _ 𝔟') (E.force Yc σ s Φ 𝔧)
    (E.force Yc σ s' Φ' 𝔧') (fun c ↦ h𝔟.mem _ c.prop) (fun c ↦ h𝔟'.mem _ c.prop)
    (by simpa using h𝔟.le) (by simpa using h𝔟'.le) (by rw [rowsOf_congr hbb])
    (by rw [force_congr h h' hΦ hs hj])
  rw [← formP_region (E.sourceSolution Yc σ s Φ 𝔧 𝔟),
    ← formP_region (E.sourceSolution Yc σ s' Φ' 𝔧' 𝔟')]
  exact h5.symm

/-! ### The covariance -/

/-- **The action of a gauge transformation on the data of the layers** (Core
`prop:parameter-field`(vi)): `Ad` at the first end of the bond. -/
def gaugeRow (u : Site (SequenceAverages.N0 T) → GLN) (𝔟 : Row) : Row := fun c ↦
  Ad (u (BlockFormDirichlet.LayerBump.initialFine T c)) (𝔟 c)

variable {u : Site (SequenceAverages.N0 T) → (Matrix (Fin N) (Fin N) ℂ)ˣ}

/-- **The transform of a quadruple of `prop:parameter-field` is one, if it is admissible.** -/
theorem IsDefinedAt.gauge (h : E.IsDefinedAt Yc σ s Φ) (hu : ∀ x, u x ∈ G.complexified)
    (hadm : WalkFamilies.Admissible E.hD E.RW
      (QXT (hM := E.hM) (hR := E.hR) G E.ccube E.cE E.RX E.γ E.β) (YSigma (S := T) m n Yc σ)
        (Φ.gauge u)) : E.IsDefinedAt Yc σ s (Φ.gauge u) where
  cells := h.cells
  norm_lt := h.norm_lt
  lie := ⟨h.lie.1, fun _ _ _ ↦ GaugeGroup.Ad_mem_lieC hG (hu _) (h.lie.2.1 _ _ _),
    fun _ ↦ GaugeGroup.Ad_mem_lieC hG (hu _) (h.lie.2.2.1 _),
    fun _ _ ↦ GaugeGroup.Ad_mem_lieC hG (hu _) (h.lie.2.2.2 _ _)⟩
  skew μ ν x := by
    change Ad (u x) (Φ.K μ ν x) = -Ad (u x) (Φ.K ν μ x)
    rw [h.skew μ ν x, Ad_neg]
  adm := hadm

/-- **The source term is covariant** (Core `prop:parameter-field`(vii)). -/
theorem force_gauge (h : E.IsDefinedAt Yc σ s Φ) (h' : E.IsDefinedAt Yc σ s (Φ.gauge u))
    (hu : ∀ x, u x ∈ G.complexified) (𝔧 : Fine) :
    (E.force Yc σ s (Φ.gauge u) (AdF1 u 𝔧)).val = AdF1 u (E.force Yc σ s Φ 𝔧).val := by
  rw [force, force, h.green_apply, h'.green_apply, compress_AdF1 hG _ hu]
  have hact : ((0 : Form2 N (SequenceAverages.N0 T)), (0 : Form0 N (SequenceAverages.N0 T)),
      AdF1 u (retainedTripleCompress hG (ZSigma E.hD m n Yc σ) 𝔧).val) =
      (divKind (N := N) (S := T) E.β).act u
        (0, 0, (retainedTripleCompress hG (ZSigma E.hD m n Yc σ) 𝔧).val) := by
    refine Prod.ext (funext fun _ ↦ funext fun _ ↦ funext fun x ↦ ?_)
      (Prod.ext (funext fun x ↦ ?_) rfl) <;>
    · change (0 : Mat) = Ad (u x) 0
      rw [Ad, mul_zero, zero_mul]
  rw [hact]
  exact opParam_gauge E.famT hu (RelativeAverage.adFEquiv u) (fun _ ↦ rfl) m n Yc _ h.adm h'.adm
    (fun i hi ↦ h.walk_subset i hi) _

/-- The transform by `u` of data which are small with the factor `16` is small. -/
theorem IsSmallData.gauge (hu : ∀ x, u x ∈ G.complexified)
    (hu' : ∀ x (X : Mat), ‖Ad (u x) X‖ ≤ 16 * ‖X‖) (h𝔟 : E.IsSmallData Yc σ 16 𝔟) :
    E.IsSmallData Yc σ 1 (gaugeRow u 𝔟) where
  mem c hc := GaugeGroup.Ad_mem_lieC hG (hu _) (h𝔟.mem c hc)
  le := by
    refine le_trans ?_ h𝔟.le
    rw [one_mul, mul_comm 16, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (layerNorm_rowAd_le _ _ (fun _ ↦ zero_le_one) hu' (rowsOf _ 𝔟)) (Real.exp_pos _).le

/-- The transforms by `u` of data and a source which are small with the factor `16` are small. -/
theorem IsSmallSource.gauge (h : E.IsDefinedAt Yc σ s Φ) (h' : E.IsDefinedAt Yc σ s (Φ.gauge u))
    (hu : ∀ x, u x ∈ G.complexified) (hu' : ∀ x (X : Mat), ‖Ad (u x) X‖ ≤ 16 * ‖X‖)
    (h𝔟 : E.IsSmallSource Yc σ s Φ 16 𝔧 𝔟) :
    E.IsSmallSource Yc σ s (Φ.gauge u) 1 (AdF1 u 𝔧) (gaugeRow u 𝔟) where
  mem c hc := GaugeGroup.Ad_mem_lieC hG (hu _) (h𝔟.mem c hc)
  le := by
    refine le_trans ?_ h𝔟.le
    rw [one_mul, mul_comm 16, mul_assoc, force_gauge h h' hu, mul_add 16]
    exact mul_le_mul_of_nonneg_left (add_le_add
      (layerNorm_rowAd_le _ _ (fun _ ↦ zero_le_one) hu' (rowsOf _ 𝔟))
      (landauFieldNorm_gauge_le _ _ (fun _ ↦ zero_le_one) hu' _)) (Real.exp_pos _).le

/-- **The function `𝓗_𝔧(s; 𝔟)` is covariant** under the complex gauge transformations with
`‖Ad_u‖ ≤ 16` which carry the quadruple to an admissible one (Core `prop:parameter-field`(vii)). -/
theorem sourceSolution_gauge (h : E.IsDefinedAt Yc σ s Φ) (h' : E.IsDefinedAt Yc σ s (Φ.gauge u))
    (hu : ∀ x, u x ∈ G.complexified) (hu' : ∀ x (X : Mat), ‖Ad (u x) X‖ ≤ 16 * ‖X‖)
    (h𝔟 : E.IsSmallSource Yc σ s Φ 16 𝔧 𝔟) :
    (E.sourceSolution Yc σ s (Φ.gauge u) (AdF1 u 𝔧) (gaugeRow u 𝔟)).val =
      AdF1 u (E.sourceSolution Yc σ s Φ 𝔧 𝔟).val := by
  have hc := E.pf Yc σ h.cells Φ.U (fun c ↦ s c) _ h.lie h.skew
  rw [Quad.move_zero_eq] at hc
  exact (hc h.adm fun c ↦ h.norm_lt c c.prop).2.2.2.2.2.2.1.2.2.2.2 u hu hu' h'.adm (rowsOf _ 𝔟) _ _
    (fun c ↦ h𝔟.mem _ c.prop) h𝔟.le (force_gauge h h' hu 𝔧)

/-- **The function `𝓗(s; 𝔟)` is covariant** under the complex gauge transformations with
`‖Ad_u‖ ≤ 16` which carry the quadruple to an admissible one (Core `prop:parameter-field`(vi)). -/
theorem solution_gauge (h : E.IsDefinedAt Yc σ s Φ) (h' : E.IsDefinedAt Yc σ s (Φ.gauge u))
    (hu : ∀ x, u x ∈ G.complexified) (hu' : ∀ x (X : Mat), ‖Ad (u x) X‖ ≤ 16 * ‖X‖)
    (h𝔟 : E.IsSmallData Yc σ 16 𝔟) :
    (E.solution Yc σ s (Φ.gauge u) (gaugeRow u 𝔟)).val = AdF1 u (E.solution Yc σ s Φ 𝔟).val := by
  have hc := E.pf Yc σ h.cells Φ.U (fun c ↦ s c) _ h.lie h.skew
  rw [Quad.move_zero_eq] at hc
  exact (hc h.adm fun c ↦ h.norm_lt c c.prop).2.2.2.2.2.1 u hu hu' h'.adm (rowsOf _ 𝔟)
    (fun c ↦ h𝔟.mem _ c.prop) h𝔟.le

/-- **The function `𝓗°(s; 𝔟)` is covariant** under the complex gauge transformations with
`‖Ad_u‖ ≤ 16` which carry the quadruple to an admissible one (Core `prop:parameter-field`(vi)). -/
theorem field_gauge (h : E.IsDefinedAt Yc σ s Φ) (h' : E.IsDefinedAt Yc σ s (Φ.gauge u))
    (hu : ∀ x, u x ∈ G.complexified) (hu' : ∀ x (X : Mat), ‖Ad (u x) X‖ ≤ 16 * ‖X‖)
    (h𝔟 : E.IsSmallData Yc σ 16 𝔟) :
    E.field Yc σ s (Φ.gauge u) (gaugeRow u 𝔟) = AdF1 u (E.field Yc σ s Φ 𝔟) := by
  have h0 : gaugeRow u (0 : Row) = 0 := funext fun c ↦ by
    rw [gaugeRow, Pi.zero_apply, Ad, mul_zero, zero_mul]
  have hz := solution_gauge h h' hu hu' (h𝔟.zero (by norm_num))
  rw [h0] at hz
  rw [field, field, solution_gauge h h' hu hu' h𝔟, hz, AdF1_sub']

end CoreLean.WilsonLoop.ParameterFamilies
