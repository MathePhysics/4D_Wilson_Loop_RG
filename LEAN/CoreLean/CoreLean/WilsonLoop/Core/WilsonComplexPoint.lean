module

public import CoreLean.WilsonLoop.Core.LumpedActionCentre
public import CoreLean.WilsonLoop.Core.OldRegionBoxAction
public import CoreLean.WilsonLoop.Core.WilsonBasePlaquettes
public import CoreLean.WilsonLoop.Core.WilsonComplexAbsorb

/-!
# The terms of the local Wilson part at a pair — `prop:wilson-local-complex`

The proof of `prop:wilson-local-complex` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`) estimates
several terms, each by constants of its own: a number `K_⋄`, a rate `δ`, a bound `a₀` of `a_⋆`, and
then small numbers.  Here the data of the proposition at one pair are one structure, and a term is a
function of it.  The class of the terms with a bound of the form of `η_c` is closed under sums, so
the choice of common constants is made once.

## Main definitions

* `CoreLean.WilsonLoop.WilsonComplexPoint`: the data of `prop:wilson-local-complex`, with the bounds
  which do not contain the constants of the steps.
* `CoreLean.WilsonLoop.WilsonComplexPoint.IsSmall`: the conditions "for `γ` small".
* `CoreLean.WilsonLoop.IsWilsonComplexTerm`: a term is at most `C₀η₁` for suitable constants, `η₁`
  the number `η_c` for the constant `1`.

## Main statements

* `CoreLean.WilsonLoop.IsWilsonComplexTerm.add`: the sum of two such terms.
* `CoreLean.WilsonLoop.WilsonComplexPoint.IsSmall.isPairCentre`: the centre of the pair.

## References

* Core, `prop:wilson-local-complex`, `lem:label-data-real`, `lem:label-data-complex`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo Blocks _root_.CoreLean.GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {L : ℕ}

omit [NeZero N] in
/-- The bounds of `lem:label-data-real` hold at vanishing fields. -/
theorem Label.IsSmallOld.IsRealFields.zero {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
    {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
    {hX : ℓ.IsSmallOld P.toOperationParams X} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G} {ε : ℝ}
    {V : GField G (C.cellNum n)} {F : Data G C.toScales}
    {B' : ∀ i, Fin 4 × Site (C.cellNum i) → Matrix (Fin N) (Fin N) ℂ}
    {B : ℓ.StageCoordinates P.toOperationParams X 𝔫.cubeTest.hG}
    (h : hX.IsRealFields hL 𝔫 ε V F B' B) : hX.IsRealFields hL 𝔫 ε V F 0 (fun _ _ ↦ 0) :=
  { h.box_zero with
    norm_coord_le := fun m hm ↦ by
      rw [Label.StageCoordinates.toForms, map_zero, norm_zero]
      exact (P.δ'_pos _).le }

/-- **The data of `prop:wilson-local-complex` at one pair** (Core): the numbers of the stages, a
small and old component `X` of a label, the averages `V`, the data `F`, the point
`x = (B', (g_jB_j)_j)` over the real fields `B`, the averages `e^{i𝔠}V` with `‖𝔠‖_∞ ≤ ρ ≤ ¼r_⋄`, and
the cutoffs `φ` of the coupling, with the bounds of the proposition.  The threshold `ε_h` is `εh`,
the radius `r_⋄` is `rd`, and `β` bounds the decrements of the coupling.

The number `ε` is the bound of the plaquettes of `V`, the size of the pair, and not `r_⋄`: only
`ε ≤ r_⋄` is asked.  It is the `ε` of `η_c`, which tends to zero with `γ` at the sizes
`ε ≤ Aα_{0,n}` and `ρ ≤ Aα_{1,n}` of the pairs (`AdmissibleConstants.exists_wilsonComplexBound_le`).
`WilsonComplexPoint.ofAdmissible` constructs the data from the hypotheses of the proposition. -/
structure WilsonComplexPoint (hr : G.IsLogRadius r) (hG : G.LieInput) (K : MinimiserConstants G r L)
    (Kd : BackgroundFieldNumbers) (eMc : ℕ) (c₉ B₈ : ℝ) where
  /-- The lattice and its cubes. -/
  {C : CubeSystem}
  hL : 28 ≤ C.L
  /-- The numbers of the stages. -/
  𝔫 : StageNumbers C G
  setting : 𝔫.MinimiserSetting K hr hG eMc
  usesMean : 𝔫.UsesMeanTransports
  /-- The order. -/
  {n : ℕ}
  /-- The label. -/
  {ℓ : Label C n}
  /-- The numbers of the operation. -/
  P : ROperationParams
  /-- The component. -/
  {X : Finset (C.pi n ℓ.ord_le).Idx}
  hX : ℓ.IsSmallOld P.toOperationParams X
  /-- The orientation of the axial gauge of the box. -/
  R : SignedPerm (Fin 4)
  /-- The averages. -/
  V : GField G (C.cellNum n)
  /-- The data outside the box. -/
  F : Data G C.toScales
  /-- The centre of the pair, at vanishing fields. -/
  Z : ℓ.RealCentre P.toOperationParams X 𝔫.cubeTest.hG
  /-- The fields `(B', (g_jB_j)_j)`. -/
  x : hX.OrderCoordinates hL hG
  /-- The real fields `(g_jB_j)_j`. -/
  B : ℓ.StageCoordinates P.toOperationParams X 𝔫.cubeTest.hG
  /-- The data of the last stage at `x`. -/
  W : Data G C.toScales
  /-- The exponents of the averages. -/
  𝔠 : ℓ.OuterCoordinates P.toOperationParams X hG
  /-- The cutoffs of the coupling. -/
  φ : ℕ → Site C.size → ℝ
  /-- The threshold `ε_h`. -/
  εh : ℝ
  /-- The bound of the decrements of the coupling. -/
  β : ℝ
  /-- The bound of the plaquettes of `V`, the size of the pair. -/
  ε : ℝ
  /-- The radius `r_⋄`. -/
  rd : ℝ
  /-- The bound of `𝔠`. -/
  ρ : ℝ
  κs_nonneg : 0 ≤ 𝔫.κs
  κs_le_one : 𝔫.κs ≤ 1
  εh_nonneg : 0 ≤ εh
  β_nonneg : 0 ≤ β
  ε_pos : 0 < ε
  ε_le : ε ≤ rd
  ρ_pos : 0 < ρ
  ρ_le : ρ ≤ rd / 4
  norm_𝔠_le : ‖𝔠‖ ≤ ρ
  /-- The bounds of `lem:label-data-real`. -/
  isRealFields : hX.IsRealFields hL 𝔫 ε V F x.1.toField B
  /-- `Z` and `W` are the data of the label at `(V, 0)` and at `(V, x)`. -/
  isRealPoint : hX.IsRealPoint hL 𝔫 Kd (2 * P.aStar) V (ℓ.pairReference P X 𝔫 K Kd R c₉ B₈ rd V)
    F.toComplex Z x B W
  /-- `F` lies in the support of `χ_{h,1/2}`. -/
  boxHalfTest_le : ℓ.boxHalfTest P X 𝔫 F ≤ ENNReal.ofReal ((1 + 𝔫.κs) / 2 * εh)
  invCouplingSq_nonneg : ∀ z, 0 ≤ invCouplingSq 𝔫.g φ n z
  /-- `lem:treated-coupling`(iii): the coupling outside `W_h`. -/
  abs_invCouplingSq_sub_le : ∀ z ∈ (C.pi n ℓ.ord_le).unionSites X,
    z ∉ ℓ.oldNbhd X (P.oldOrder n) 0 →
      |invCouplingSq 𝔫.g φ n z - (𝔫.g n ^ 2)⁻¹| ≤ (P.depth + 1) * β
  /-- `lem:treated-coupling`(ii): the coupling in the layers of `W_h`. -/
  invCouplingSq_le : ∀ j ≤ P.oldOrder n, ∀ z ∈ ℓ.oldLayer P.toOperationParams X j,
    invCouplingSq 𝔫.g φ n z ≤ oldCouplingBound (𝔫.g n) P.depth (P.oldOrder n) j

variable {hr : G.IsLogRadius r} {hG : G.LieInput} {K : MinimiserConstants G r L}
  {Kd : BackgroundFieldNumbers} {eMc : ℕ} {c₉ B₈ : ℝ}

namespace WilsonComplexPoint

variable (p : WilsonComplexPoint hr hG K Kd eMc c₉ B₈)

/-- The reference data of the box as a function of the averages. -/
abbrev reference : Config N (p.C.cellNum p.n) → ComplexData N p.C.toScales :=
  p.ℓ.pairReference p.P p.X p.𝔫 K Kd p.R c₉ B₈ p.rd p.V

/-- **The action of `c^{(0)}_X[e^{i𝔠}V; x]` on the plaquettes of `X`** with the weight `w`, as a
function of `(𝔠, x)`. -/
abbrev action (w : Site p.C.size × Fin 4 × Fin 4 → ℝ) :
    p.ℓ.OuterCoordinates p.P.toOperationParams p.X hG × p.hX.OrderCoordinates p.hL hG → ℂ :=
  p.hX.lumpedAction p.hL p.𝔫 p.Z p.V p.reference p.F.toComplex w

/-- The configuration `c^{(0)}_X[e^{i𝔠}V; x]`, as a function of `(𝔠, x)`. -/
abbrev labelConfig :
    p.ℓ.OuterCoordinates p.P.toOperationParams p.X hG × p.hX.OrderCoordinates p.hL hG →
      Config N p.C.size :=
  p.hX.labelConfigFamily p.hL p.𝔫 p.Z p.V p.reference p.F.toComplex 0

/-- The background `U^r_0[e^{i𝔠}V]` of the box. -/
abbrev boxConfig (𝔠 : p.ℓ.OuterCoordinates p.P.toOperationParams p.X hG) : Config N p.C.size :=
  p.ℓ.pairBoxConfig p.P p.X p.𝔫 K Kd p.R c₉ B₈ p.rd p.V (𝔠.move p.V)

/-- The function `g''(·)⁻²` of the sites. -/
abbrev weight : Site p.C.size → ℝ := invCouplingSq p.𝔫.g p.φ p.n

/-- The number `g_n⁻²`. -/
abbrev lastWeight : ℝ := (p.𝔫.g p.n ^ 2)⁻¹

/-- The number `η_c` of `prop:wilson-local-complex` for the constant `1`. -/
def bound (C₂₄ Kc δ : ℝ) : ℝ :=
  wilsonComplexBound p.C p.P p.n 1 δ C₂₄ Kc p.𝔫.κs (p.𝔫.g p.n) p.εh p.β p.ε p.rd p.ρ

/-- **The conditions "for `γ` small"** of `prop:wilson-local-complex`, at `a_⋆ = a`. -/
structure IsSmall (C₂₄ Kc δ a c : ℝ) : Prop where
  aStar_eq : p.P.aStar = a
  isWilsonComplexSmall :
    IsWilsonComplexSmall p.C p.P p.n δ C₂₄ Kc c p.β (p.𝔫.g p.n) p.εh p.rd

theorem lastWeight_nonneg : 0 ≤ p.lastWeight := by positivity

theorem lastWeight_le_oldCouplingBound (j : ℕ) :
    p.lastWeight ≤ oldCouplingBound (p.𝔫.g p.n) p.P.depth (p.P.oldOrder p.n) j := by
  unfold oldCouplingBound
  refine le_mul_of_one_le_left p.lastWeight_nonneg ?_
  have h₁ : (0 : ℝ) ≤ p.P.depth := Nat.cast_nonneg _
  have h₂ : (0 : ℝ) ≤ (p.P.oldOrder p.n - j : ℕ) := Nat.cast_nonneg _
  nlinarith [mul_nonneg h₁ h₂]

theorem rd_pos : 0 < p.rd := p.ε_pos.trans_le p.ε_le

theorem ρ_lt : p.ρ < p.rd := by linarith [p.ρ_le, p.rd_pos]

/-- `η_c ≥ 0`. -/
theorem bound_nonneg {C₂₄ Kc δ : ℝ} (hC₂₄ : 0 ≤ C₂₄) (hKc : 0 ≤ Kc) : 0 ≤ p.bound C₂₄ Kc δ :=
  (wilsonExpTerm_nonneg zero_le_one).trans (wilsonExpTerm_le_wilsonComplexBound zero_le_one hC₂₄ hKc
    p.κs_nonneg p.εh_nonneg p.β_nonneg p.ε_pos.le p.rd_pos.le p.ρ_pos.le)

/-- `‖B'‖_∞ ≤ δ'_n`. -/
theorem norm_fst_le : ‖p.x.1‖ ≤ p.P.δ' p.n := by
  have hd := (p.P.δ'_pos p.n).le
  refine (pi_norm_le_iff_of_nonneg hd).2 fun i ↦ (pi_norm_le_iff_of_nonneg hd).2 fun b ↦ ?_
  have h := (p.isRealFields.box i (Nat.le_of_lt_succ i.isLt) b b.2).2
  rwa [Label.IsSmallOld.BoxCoordinates.toField, dite_eq_left (Nat.le_of_lt_succ i.isLt),
    extendLieC_apply_of_mem _ b.2] at h

/-- The coordinates `g_jB_j` have values in `𝔤`, and `g_j‖B_j‖_∞ ≤ δ'_j`. -/
theorem snd_apply (j : Ico (p.P.oldOrder p.n) p.n) (b) :
    (∃ Y : LieSpace hG, LieSpace.toLieC hG Y = p.x.2 j b) ∧ ‖p.x.2 j b‖ ≤ p.P.δ' j := by
  obtain ⟨j, hj⟩ := j
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (mem_Ico.1 hj).1
  have hm := (mem_Ico.1 hj).2
  obtain ⟨⟨μ, y⟩, hb⟩ := b
  have h₁ : ((p.x.2 ⟨_, hj⟩ ⟨(μ, y), hb⟩ : G.lieCSubmodule hG) : Matrix (Fin N) (Fin N) ℂ) =
      p.B.toForms m hm μ y := by
    rw [← p.isRealPoint.coord_eq]
    exact (extendLieC_apply_of_mem _ hb).symm
  have h₂ : p.B.toForms m hm μ y = LieSpace.val (p.B m hm ⟨(μ, y), hb⟩) := lieForm_apply_of_mem _ hb
  refine ⟨⟨p.B m hm ⟨(μ, y), hb⟩, Subtype.ext ?_⟩, ?_⟩
  · rw [h₁, h₂]
    rfl
  · refine (congrArg norm h₁).trans_le (le_trans ?_ (p.isRealFields.norm_coord_le m hm))
    exact (norm_le_pi_norm (p.B.toForms m hm μ) y).trans (norm_le_pi_norm (p.B.toForms m hm) μ)

theorem norm_snd_apply_le (j) : ‖p.x.2 j‖ ≤ p.P.δ' j :=
  (pi_norm_le_iff_of_nonneg (p.P.δ'_pos _).le).2 fun b ↦ (p.snd_apply j b).2

/-- The bounds of `lem:label-data-real` at vanishing fields, for the radius `r_⋄`. -/
theorem isRealFields_zero : p.hX.IsRealFields p.hL p.𝔫 p.rd p.V p.F 0 (fun _ _ ↦ 0) :=
  { p.isRealFields.zero with plaqSmallOn := p.isRealFields.plaqSmallOn.mono p.ε_le }

namespace IsSmall

variable {p} {C₂₄ Kc δ a c : ℝ} (h : p.IsSmall C₂₄ Kc δ a c)

include h

/-- `‖x‖_∞ ≤ δ'_n`. -/
theorem norm_le : ‖p.x‖ ≤ p.P.δ' p.n :=
  max_le p.norm_fst_le <| (pi_norm_le_iff_of_nonneg (p.P.δ'_pos _).le).2 fun j ↦
    (p.norm_snd_apply_le j).trans
      (h.isWilsonComplexSmall.δ'_le j (mem_Ico.1 j.2).1 (mem_Ico.1 j.2).2.le)

theorem norm_lt : ‖p.x‖ < p.rd := by
  linarith [h.norm_le, h.isWilsonComplexSmall.δ'_le_half, p.rd_pos]

/-- **The centre of the pair** (Core, `lem:label-data-real`(i)). -/
theorem isPairCentre {c₁₀ : ℝ} (hc : c ≤ c₁₀) :
    p.hX.IsPairCentre p.hL p.𝔫 K Kd p.R c₉ B₈ c₁₀ p.rd (2 * a) p.V p.F.toComplex p.Z where
  pos := p.rd_pos
  pow_sixteen := h.isWilsonComplexSmall.boxGeneral_fst.trans (by linarith)
  pow_five := h.isWilsonComplexSmall.boxGeneral_snd.trans (by linarith)
  plaqSmallOn := p.isRealFields.plaqSmallOn.mono p.ε_le
  data_eq := p.isRealPoint.centre_data
  coord_eq := p.isRealPoint.centre_coord
  isRegularCentre := h.aStar_eq ▸ p.isRealPoint.isRegularCentre

/-- The size of the moves for a smaller number `K_⋄`. -/
theorem move_le {Kc₁ c₁ : ℝ} (hC₂₄ : 0 ≤ C₂₄) (hKc₁ : 0 ≤ Kc₁) (hK : Kc₁ ≤ Kc) (hc : c ≤ c₁) :
    labelMoveSize p.C p.P.toOperationParams Kc₁ C₂₄ p.rd ≤ c₁ :=
  (labelMoveSize_mono hKc₁ hK hC₂₄ p.rd_pos.le le_rfl).trans
    (h.isWilsonComplexSmall.move_le.trans hc)

/-- The size of the real fields for a larger rate `δ`. -/
theorem size_le {δ₁ c₁ : ℝ} (hδ : δ ≤ δ₁) (hc : c ≤ c₁) :
    Label.labelDataSize p.C p.P p.n δ₁ p.rd ≤ c₁ :=
  (Label.labelDataSize_antitone hδ).trans (h.isWilsonComplexSmall.size_le.trans hc)

end IsSmall

end WilsonComplexPoint

/-! ### The class of the terms -/

/-- **The terms with a bound of the form of `η_c`** (Core, `prop:wilson-local-complex`).  The order
of the constants is that of the proposition: `K_⋄`, `C₀`, the rate `δ` and the bound `a₀` of `a_⋆`,
then `a_⋆`, and then the bound `c₀` of the numbers which are small with `γ`.  Every larger `K_⋄`
and every smaller positive `δ` and `a_⋆` and every smaller `c` are admitted. -/
def IsWilsonComplexTerm (C₂₄ : ℝ) (f : WilsonComplexPoint hr hG K Kd eMc c₉ B₈ → ℝ) : Prop :=
  ∃ Kc₀ C₀ δ₀ a₀ : ℝ, 1 ≤ Kc₀ ∧ 0 ≤ C₀ ∧ 0 < δ₀ ∧ 0 < a₀ ∧ ∀ Kc, Kc₀ ≤ Kc →
    ∀ δ, 0 < δ → δ ≤ δ₀ → ∀ a, 0 < a → a ≤ a₀ → ∃ c₀ > 0, ∀ c ≤ c₀,
      ∀ p : WilsonComplexPoint hr hG K Kd eMc c₉ B₈, p.IsSmall C₂₄ Kc δ a c →
        f p ≤ C₀ * p.bound C₂₄ Kc δ

namespace IsWilsonComplexTerm

variable {C₂₄ : ℝ} {f f' : WilsonComplexPoint hr hG K Kd eMc c₉ B₈ → ℝ}

/-- The sum of two terms. -/
theorem add (h : IsWilsonComplexTerm C₂₄ f) (h' : IsWilsonComplexTerm C₂₄ f') :
    IsWilsonComplexTerm C₂₄ fun p ↦ f p + f' p := by
  obtain ⟨Kc₁, C₁, δ₁, a₁, hKc₁, hC₁, hδ₁, ha₁, h⟩ := h
  obtain ⟨Kc₂, C₂, δ₂, a₂, -, hC₂, hδ₂, ha₂, h'⟩ := h'
  refine ⟨max Kc₁ Kc₂, C₁ + C₂, min δ₁ δ₂, min a₁ a₂, hKc₁.trans (le_max_left _ _),
    add_nonneg hC₁ hC₂, lt_min hδ₁ hδ₂, lt_min ha₁ ha₂, fun Kc hKc δ hδ₀ hδ a ha haa ↦ ?_⟩
  obtain ⟨hKc₁, hKc₂⟩ := max_le_iff.1 hKc
  obtain ⟨hδ₁, hδ₂⟩ := le_min_iff.1 hδ
  obtain ⟨haa₁, haa₂⟩ := le_min_iff.1 haa
  obtain ⟨d₁, hd₁, h⟩ := h Kc hKc₁ δ hδ₀ hδ₁ a ha haa₁
  obtain ⟨d₂, hd₂, h'⟩ := h' Kc hKc₂ δ hδ₀ hδ₂ a ha haa₂
  refine ⟨min d₁ d₂, lt_min hd₁ hd₂, fun c hc p hp ↦ ?_⟩
  obtain ⟨hc₁, hc₂⟩ := le_min_iff.1 hc
  rw [add_mul]
  exact add_le_add (h c hc₁ p hp) (h' c hc₂ p hp)

/-- A term which is smaller than another one. -/
theorem mono (h : IsWilsonComplexTerm C₂₄ f) (hf : ∀ p, f' p ≤ f p) :
    IsWilsonComplexTerm C₂₄ f' := by
  obtain ⟨Kc₁, C₁, δ₁, a₁, hKc₁, hC₁, hδ₁, ha₁, h⟩ := h
  refine ⟨Kc₁, C₁, δ₁, a₁, hKc₁, hC₁, hδ₁, ha₁, fun Kc hKc δ hδ₀ hδ a ha haa ↦ ?_⟩
  obtain ⟨d, hd, h⟩ := h Kc hKc δ hδ₀ hδ a ha haa
  exact ⟨d, hd, fun c hc p hp ↦ (hf p).trans (h c hc p hp)⟩

end IsWilsonComplexTerm

end CoreLean.WilsonLoop
